"""Small exact probability spaces. No external data, floats or sampling."""
from fractions import Fraction as F


def require(ok, name):
    if not ok:
        raise AssertionError(name)


def experiment(d, edges, weights, k, p, steps):
    total = sum(weights)
    pi = tuple(F(w, total) for w in weights)
    labels = range(len(edges))
    masks = range(2**d)
    size = int.bit_count
    ell = max(map(size, edges))
    require(len(edges) == len(weights) and min(weights) >= 0, "prior")
    require(0 < p < 1 and p*k >= F(16, 3), "rate")
    noise = tuple(p**size(w)*(1-p)**(d-size(w)) for w in masks)
    require(sum(noise) == 1, "noise")
    # Store unconditional masses, indexed by the actual noise prefix and label.
    levels = [{(): pi}]
    nulls = 0
    for i in range(steps+1):
        nxt = {}
        for path, masses in levels[i].items():
            prob = sum(masses)
            seen = 0
            product_mass = F(1)
            for w in path:
                seen |= w
                product_mass *= noise[w]
            require(prob == product_mass, "product marginal")
            left = [e & ~seen for e in edges]
            for t in masks:
                inc = sum(masses[a] for a in labels if t & left[a] == t)
                require(inc*k**size(t) <= prob, "conditional spread")
            if i == steps:
                continue
            # Sum over actual noise first. Joint masses contain the prefix factor.
            joint = [[F(0) for a in labels] for y in masks]
            for w in masks:
                for a in labels:
                    joint[w | left[a]][a] += noise[w]*masses[a]
            obs = [sum(row) for row in joint]
            nulls += obs.count(0)
            for y in masks:
                for a in labels:
                    want = (noise[y]*masses[a]/p**size(left[a])
                            if y & left[a] == left[a] else 0)
                    require(joint[y][a] == want, "union likelihood")
            law = [[F(0) for a in labels] for b in labels]
            for w in masks:
                node = [F(0) for b in labels]
                for a in labels:
                    if not masses[a]:
                        continue
                    y = w | left[a]
                    for b in labels:
                        part = noise[w]*masses[a]*joint[y][b]/obs[y]
                        if part:
                            require(left[b] & ~w & ~left[a] == 0, "containment")
                        node[b] += part
                        law[b][a] += part
                if d == 1 and not path and w == 1:
                    require(node[1]/noise[w] == F(4, 25), "posterior hit")
                    require((node[0]+node[1]/2)/noise[w] == F(23, 25), "retained")
                    require(pi[0]+pi[1]/2 == F(15, 16), "reset")
                nxt[path+(w,)] = tuple(node)
            first = second = F(0)
            for a in labels:
                for b in labels:
                    require(law[b][a] == law[a][b], "posterior symmetry")
                    overlap = size(left[b] & left[a])
                    test = F(4**overlap, 2**size(left[b]))
                    first += law[b][a]*test
                    second += masses[a]*masses[b]*test**2/p**overlap
            require(first**2 <= second <= prob**2, "untruncated square")
        if i < steps:
            levels.append(nxt)
    # Recover every earlier law independently by projecting only the last level.
    for j, early in enumerate(levels):
        back = {path: [F(0) for b in labels] for path in early}
        for path, row in levels[-1].items():
            for b in labels:
                back[path[:j]][b] += row[b]
        require(all(tuple(back[h]) == early[h] for h in early), "prefix law")

    bills = [F(0) for j in range(steps)]
    mean = min_mean = upper_tail = min_tail = F(0)
    threshold = p*(2*ell + steps**2)
    for path, row in levels[-1].items():
        costs = []
        for b, edge in enumerate(edges):
            rest = edge
            counts = [size(rest)]
            direct = F(0)
            for j, w in enumerate(path):
                direct += size(w & rest)*(1-(1-p)**(j+1))
                rest &= ~w
                counts.append(size(rest))
                bills[j] += row[b]*F(2)**(2*counts[j+1]-counts[j])
            direct += size(rest)
            recursive = F(0)
            for x in range(d):
                if (edge >> x) & 1:
                    val = F(1)
                    for w in path[::-1]:
                        val = p if (w >> x) & 1 else p+(1-p)*val
                    recursive += val
            require(direct == recursive, "endpoint recursion")
            require(direct <= p*sum(counts[:-1])+counts[-1], "area")
            costs.append(direct)
            mean += row[b]*direct
            upper_tail += row[b]*(direct > threshold)
        min_mean += sum(row)*min(costs)
        min_tail += sum(row)*(min(costs) > threshold)
    require(all(t <= 1 for t in bills), "terminal bills")
    initial = sum(pi[b]*size(edges[b]) for b in labels)
    require(min_mean <= mean <= (2*p+F(1, 2**steps))*initial, "means")
    require(min_tail <= upper_tail <= F(ell+steps, 2**steps), "strict tails")
    print("d, steps, leaves, nulls, mean, minimum mean:", d, steps,
          len(levels[-1]), nulls, mean, min_mean)
    return nulls, min_mean


def main():
    experiment(0, [0], [1], 7, F(6, 7), 2)
    experiment(1, [0, 1], [7, 1], 8, F(3, 4), 3)
    experiment(2, [0, 1, 2, 3, 3], [98, 14, 14, 1, 1], 8, F(2, 3), 3)
    experiment(2, [0, 1, 2, 3], [49, 7, 7, 1], 8, F(3, 4), 0)
    experiment(3, [0, 1, 2, 4, 7], [61, 1, 1, 1, 0], 8, F(3, 4), 2)
    # With only singleton labels the minimum is p unless every vertex misses.
    p = F(6, 7)
    nulls, value = experiment(7, [1 << i for i in range(7)], [1]*7, 7, p, 1)
    require(nulls > 0 and value == p+(1-p)**8, "nonempty minimum")
    print("Exact checks passed.")


if __name__ == "__main__":
    main()
