import Std

/- Finite rational averages. All identities of a particular law are hypotheses
   on structures or functions, not additions to the logical environment. -/
namespace Drift

structure Avg (α : Type) where
  ev : (α → Rat) → Rat
  const : ∀ c, ev (fun _ => c) = c
  add : ∀ f g, ev (fun x => f x + g x) = ev f + ev g
  scale : ∀ c f, ev (fun x => c * f x) = c * ev f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → ev f ≤ ev g

variable {α β σ Y : Type}

theorem Avg.congr (P : Avg α) {f g} (h : ∀ x, f x = g x) :
    P.ev f = P.ev g := congrArg P.ev (funext h)

theorem Avg.pos (P : Avg α) {f} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.ev f := by
  exact (P.const 0) ▸ (P.mono (f := fun _ => 0) h)

def joint (P : Avg α) (K : α → Avg β) : Avg (α × β) where
  ev f := P.ev fun x => (K x).ev fun y => f (x,y)
  const c := by simp only [Avg.const]
  add f g := by simp only [Avg.add]
  scale c f := by simp only [Avg.scale]
  mono h := P.mono fun x => (K x).mono fun y => h (x,y)

theorem sq (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have t := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
  grind

theorem jensen (P : Avg α) (f : α → Rat) :
    (P.ev f)^2 ≤ P.ev (fun x => f x ^ 2) := by
  have h := P.mono (f := fun x => (2 * P.ev f) * f x)
    (g := fun x => f x ^ 2 + (P.ev f)^2) (fun x => by
      have := sq (f x - P.ev f)
      grind)
  rw [P.scale, P.add, P.const] at h
  grind

-- The product indexed by a list; an empty product is one.
def prod (f : α → Rat) : List α → Rat
  | [] => 1
  | x :: xs => f x * prod f xs

def bit (b : Bool) : Rat := if b then 1 else 0

def ov (b : α → Bool) (l : List α) := (l.filter b).length

def factor (t : Rat) (b : Bool) : Rat := if b then t else 1

-- Expansion with an arbitrary nonnegative prefactor. The hypothesis is
-- the scaled inclusion bound for every sublist, not a moment bound.
theorem expand (M : Avg σ) (hit : σ → α → Bool) (t : Rat) (ht : 0 ≤ t)
    (l : List α) (w : σ → Rat) (hw : ∀ a, 0 ≤ w a) (c : Rat)
    (h : ∀ u, u.Sublist l →
       M.ev (fun a => w a * prod (fun x => t * bit (hit a x)) u) ≤ c * 3^u.length) :
    M.ev (fun a => w a * prod (fun x => factor t (hit a x)) l) ≤ c * 4^l.length := by
  induction l generalizing w c with
  | nil => simpa [prod] using h [] (.slnil)
  | cons x l ih =>
    have r := ih w hw c (fun u hu => h u (.cons _ hu))
    let v := fun a => w a * (t * bit (hit a x))
    have hv : ∀ a, 0 ≤ v a := by
      intro a
      apply Rat.mul_nonneg (hw a)
      apply Rat.mul_nonneg ht
      unfold bit
      split <;> decide
    have s := ih v hv (c*3) (by
      intro u hu
      have d := h (x::u) (.cons_cons _ hu)
      simp only [prod, List.length_cons, Rat.pow_succ] at d
      unfold v
      rw [show c*3*3^u.length = c*(3^u.length*3) by grind]
      simpa only [Rat.mul_assoc] using d)
    let f := fun a => prod (fun y => factor t (hit a y)) l
    have m : M.ev (fun a => w a * prod (fun y => factor t (hit a y)) (x::l)) ≤
        M.ev (fun a => w a * f a + v a * f a) := by
      apply M.mono
      intro a
      have nn : 0 ≤ f a := by
        unfold f
        clear h r s ih
        induction l with
        | nil => exact (by decide : (0:Rat) ≤ 1)
        | cons y l i =>
          apply Rat.mul_nonneg _ i
          simp only [factor]
          split <;> first | exact ht | decide
      have z := Rat.mul_nonneg (hw a) nn
      change w a * (factor t (hit a x) * f a) ≤ _
      unfold v factor bit
      split <;> grind
    rw [M.add] at m
    unfold f at m
    rw [List.length_cons, Rat.pow_succ]
    grind


def ticket (i n : Nat) : Rat := 4^i * (1/2:Rat)^n

theorem cancel (n : Nat) : ((1/2:Rat)^n)^2 * 4^n = 1 := by
  induction n with
  | zero => grind
  | succ n ih =>
    rw [Rat.pow_succ _ n, Rat.pow_succ _ n]
    grind

theorem four (i : Nat) : ((4:Rat)^i)^2 = 16^i := by
  induction i with
  | zero => grind
  | succ i ih =>
    rw [Rat.pow_succ _ i, Rat.pow_succ _ i]
    grind

-- At observation y the planted/null density ratio is z y. L y a is the
-- likelihood for planting a. Calibration suffices even on zero fibres.
structure Channel (M : Avg σ) (Q : Avg Y) where
  post : Y → Avg σ
  L : Y → σ → Rat
  z : Y → Rat
  cal : ∀ y f, z y * (post y).ev f = M.ev (fun a => L y a * f a)
  swap : ∀ f : Y → σ → σ → Rat,
    Q.ev (fun y => M.ev (fun b => M.ev (fun a => f y b a))) =
    M.ev (fun b => M.ev (fun a => Q.ev (fun y => f y b a)))

variable {M : Avg σ} {Q : Avg Y}

def pair (C : Channel M Q) (y : Y) := joint (C.post y) (fun _ => C.post y)

theorem double (C : Channel M Q) (g : σ → σ → Rat) :
    (Q.ev (fun y => C.z y * (pair C y).ev (fun u => g u.1 u.2)))^2 ≤
    M.ev (fun b => M.ev (fun a => (Q.ev fun y => C.L y b * C.L y a) * (g b a)^2)) := by
  refine Rat.le_trans (jensen Q _) ?_
  have e := C.swap (fun y b a => (g b a)^2 * (C.L y b * C.L y a))
  simp only [Avg.scale] at e
  have d : M.ev (fun b => M.ev (fun a => (Q.ev fun y => C.L y b * C.L y a) * (g b a)^2)) =
      Q.ev (fun y => M.ev (fun b => M.ev (fun a => (g b a)^2 * (C.L y b * C.L y a)))) := by
    rw [e]
    exact M.congr fun b => M.congr fun a => Rat.mul_comm _ _
  rw [d]
  apply Q.mono
  intro y
  let f := fun u : σ × σ => g u.1 u.2
  have v := Rat.mul_le_mul_of_nonneg_left (jensen (pair C y) f) (sq (C.z y))
  refine Rat.le_trans (b := C.z y * C.z y * ((pair C y).ev f)^2) (by unfold f; grind)
    (Rat.le_trans v ?_)
  apply (show ∀ {x y : Rat}, x = y → x ≤ y by intros; grind)
  change C.z y * C.z y * ((C.post y).ev fun b => (C.post y).ev fun a => (g b a)^2) = _
  rw [Rat.mul_assoc, ← Avg.scale, C.cal]
  apply M.congr
  intro b
  rw [C.cal, ← Avg.scale]
  exact M.congr fun a => by grind

def credit (C : Channel M Q) (hit : σ → α → Bool) (items : σ → List α) :=
  Q.ev (fun y => C.z y * (pair C y).ev (fun u =>
    ticket (ov (hit u.2) (items u.1)) (items u.1).length))

theorem contraction (C : Channel M Q) (hit : σ → α → Bool)
    (items : σ → List α) (t : Rat) (ht : 0 ≤ t)
    (spread : ∀ b u, u.Sublist (items b) →
        M.ev (fun a => prod (fun x => t * bit (hit a x)) u) ≤ 3^u.length)
    (gram : ∀ b a, (Q.ev fun y => C.L y b * C.L y a) * 16^ov (hit a) (items b)
        ≤ prod (fun x => factor t (hit a x)) (items b)) :
    credit C hit items ≤ 1 := by
  have h : (credit C hit items)^2 ≤ 1 := by
    refine Rat.le_trans (double C (fun b a => ticket (ov (hit a) (items b)) (items b).length)) ?_
    rw [← M.const (1:Rat)]
    apply M.mono
    intro b
    let n := (items b).length
    let c := ((1/2:Rat)^n)^2
    have hc : 0 ≤ c := by unfold c; rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]; simp only [Rat.one_mul]; exact sq _
    have r := expand M hit t ht (items b) (fun _ => c) (fun _ => hc) c (by
      intro u hu
      rw [M.scale]
      exact Rat.mul_le_mul_of_nonneg_left (spread b u hu) hc)
    rw [show c * 4^(items b).length = 1 from cancel n] at r
    refine Rat.le_trans (M.mono ?_) r
    intro a
    have e := Rat.mul_le_mul_of_nonneg_left (gram b a) hc
    rw [← four] at e
    unfold ticket
    change _ * (4^_ * (1/2:Rat)^n)^2 ≤ _
    unfold c at *
    grind
  by_cases f : credit C hit items ≤ 1
  · exact f
  have v := sq (credit C hit items - 1)
  grind


-- Exact pair likelihood for a Bernoulli observation, expressed with r=1/p.
theorem factors (b : α → Bool) (l : List α) (r : Rat) :
    r ^ ov b l * 16^ov b l = prod (fun x => factor (16*r) (b x)) l := by
  induction l with
  | nil => simp [prod, ov]
  | cons x l ih =>
    unfold ov at *
    unfold factor at ih
    cases e : b x <;> simp only [List.filter_cons, prod, factor, e, Bool.false_eq_true, ite_false, ite_true, List.length_cons, Rat.pow_succ] <;> grind

theorem roundBound (C : Channel M Q) (hit : σ → α → Bool)
    (items : σ → List α) (r : Rat) (hr : 0 ≤ r)
    (spread : ∀ b u, u.Sublist (items b) →
        M.ev (fun a => prod (fun x => (16*r) * bit (hit a x)) u) ≤ 3^u.length)
    (gram : ∀ b a, (Q.ev fun y => C.L y b * C.L y a) = r^ov (hit a) (items b)) :
    credit C hit items ≤ 1 := by
  apply contraction C hit items (16*r) (Rat.mul_nonneg (by decide) hr) spread
  intro b a
  rw [gram, factors]
  grind

theorem ticket_pos (a b : Nat) : 0 ≤ ticket a b :=
  Rat.mul_nonneg (Rat.pow_nonneg (by decide)) (Rat.pow_nonneg (by grind))

theorem lower (a b : Nat) : 2 + 2*(a:Rat) ≤ (b:Rat) + 2 * ticket a b := by
  induction a generalizing b with
  | zero =>
    have := ticket_pos 0 b
    match b with
    | 0 => simp [ticket]; grind
    | 1 => simp [ticket]; grind
    | n+2 => grind
  | succ a ih =>
    have h := ih 0
    have hn : 0 ≤ (a:Rat) := by grind
    match b with
    | 0 | 1 =>
      simp only [ticket, Rat.pow_succ, Rat.pow_zero] at *
      grind
    | n+2 =>
      specialize ih n
      simp only [ticket, Rat.pow_succ] at *
      grind

theorem half (P : Avg α) (a b : α → Nat)
    (h : P.ev (fun x => ticket (a x) (b x)) ≤ 1) :
    2 * P.ev (fun x => (a x : Rat)) ≤ P.ev (fun x => (b x : Rat)) := by
  have v := P.mono (fun x => lower (a x) (b x))
  simp only [Avg.add, Avg.scale, Avg.const] at v
  grind

def total {γ : Type} [Zero γ] [Add γ] (f : Nat → γ) : Nat → γ
  | 0 => 0
  | k+1 => total f k + f k

variable (P : Avg α) (N : Nat → α → Nat)

def mean (i : Nat) := P.ev fun x => (N i x : Rat)

def Good : Prop := ∀ i, P.ev (fun x => ticket (N (i+1) x) (N i x)) ≤ 1

theorem geom (h : Good P N) (m : Nat) :
    (2:Rat)^m * mean P N m ≤ mean P N 0 ∧
    total (mean P N) m + 2 * mean P N m ≤ 2 * mean P N 0 := by
  induction m with
  | zero => simp [total]; grind
  | succ m ih =>
    have s : 2 * mean P N (m+1) ≤ mean P N m := half P _ _ (h m)
    have := Rat.mul_le_mul_of_nonneg_left s (Rat.pow_nonneg (a:=2) (n:=m) (by decide))
    rw [Rat.pow_succ, total]
    grind

theorem ev_total (f : Nat → α → Rat) (m : Nat) :
    P.ev (fun x => total (fun i => f i x) m) = total (fun i => P.ev (f i)) m := by
  induction m with
  | zero => simp [total, Avg.const]
  | succ m ih => simp only [total, Avg.add, ih]

theorem expense (h : Good P N) (m : Nat) (cost : α → Rat) (p : Rat) (hp : 0 ≤ p)
    (cap : ∀ x, cost x ≤ p * total (fun i => (N i x : Rat)) m + (N m x : Rat)) :
    P.ev cost ≤ 2*p*mean P N 0 + mean P N m := by
  have t := P.mono cap
  rw [P.add, P.scale, ev_total P (fun i x => (N i x : Rat))] at t
  have u : 0 ≤ mean P N m := P.pos (fun x => by grind)
  have v := Rat.mul_le_mul_of_nonneg_left (geom P N h m).2 hp
  have w := Rat.mul_nonneg hp u
  unfold mean at *
  grind

theorem ticket_shift (a b : Nat) : ticket a b * 2^b = (2:Rat)^(2*a) := by
  induction b with
  | zero =>
    simp only [ticket, Rat.pow_zero, Rat.mul_one]
    induction a with
    | zero => grind
    | succ a ih =>
      rw [show 2*(a+1) = 2*a+1+1 by omega, Rat.pow_succ, Rat.pow_succ, Rat.pow_succ]
      grind
  | succ b ih =>
    unfold ticket at *
    rw [Rat.pow_succ _ b, Rat.pow_succ _ b]
    grind

theorem two_sum (m n : Nat) : (2:Rat)^(m+n) = 2^m*2^n := by
  induction n with
  | zero => grind
  | succ n ih =>
    rw [Nat.add_succ, Rat.pow_succ _ (m+n), Rat.pow_succ _ n, ih]
    grind

theorem two_mono {m n : Nat} (h : m ≤ n) : (2:Rat)^m ≤ 2^n := by
  induction h with
  | refl => grind
  | @step n _ ih =>
    have := Rat.pow_nonneg (a:=2) (n:=n) (by decide)
    rw [Rat.pow_succ]
    grind

theorem big (a b m : Nat) (h : b+m ≤ 2*a) : (2:Rat)^m ≤ ticket a b := by
  apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (a:=2) (n:=b) (by decide))
  rw [← two_sum, Rat.mul_comm _ (ticket a b), ticket_shift]
  exact two_mono h

def bills (f : Nat → Nat) (m : Nat) := total (fun i => ticket (f (i+1)) (f i)) m

theorem bills_pos (f : Nat → Nat) (m : Nat) : 0 ≤ bills f m := by
  induction m with
  | zero => unfold bills; rw [total]; grind
  | succ m ih =>
    have := ticket_pos (f (m+1)) (f m)
    unfold bills at *
    rw [total]
    grind

theorem budget (f : Nat → Nat) (k m : Nat) (h : bills f k < 2^m) :
    total (fun i => (f i : Rat)) k + 2*(f k : Rat) ≤ 2*(f 0 : Rat)+(k:Rat)*m := by
  induction k with
  | zero => rw [total]; grind
  | succ k ih =>
    change bills f k + ticket (f (k+1)) (f k) < _ at h
    have a := bills_pos f k
    have b := ticket_pos (f (k+1)) (f k)
    specialize ih (by grind)
    have d : 2*f (k+1) < f k+m := by
      by_cases e : f k+m ≤ 2*f (k+1)
      · have := big _ _ _ e
        grind
      · omega
    rw [total]
    have dd : 2*(f (k+1):Rat) ≤ f k + (m:Rat) := by
      have := Rat.natCast_le_natCast.mpr (Nat.le_of_lt d)
      grind
    grind

theorem bills_mean (h : Good P N) (m : Nat) :
    P.ev (fun x => bills (fun i => N i x) m) ≤ (m : Rat) := by
  induction m with
  | zero => simp [bills, total, Avg.const]
  | succ m ih =>
    have := h m
    unfold bills at *
    rw [show (fun x => total (fun i => ticket (N (i+1) x) (N i x)) (m+1)) =
        fun x => total (fun i => ticket (N (i+1) x) (N i x)) m +
          ticket (N (m+1) x) (N m x) from rfl, P.add]
    grind

def fail (cost : Rat) (limit : Rat) : Rat := if limit < cost then 1 else 0

theorem tail (h : Good P N) (m l : Nat) (cost : α → Rat) (p : Rat) (hp : 0 ≤ p)
    (start : ∀ x, N 0 x ≤ l)
    (cap : ∀ x, cost x ≤ p * total (fun i => (N i x : Rat)) m + (N m x : Rat)) :
    (2:Rat)^m * P.ev (fun x => fail (cost x) (p*(2*(l:Rat)+(m:Rat)*m))) ≤
      (l:Rat) + m := by
  let a := fun x => fail (cost x) (p*(2*(l:Rat)+(m:Rat)*m))
  have d : ∀ x, (2:Rat)^m * a x ≤ (2:Rat)^m * N m x + bills (fun i => N i x) m := by
    intro x
    have g := bills_pos (fun i => N i x) m
    have q := Rat.pow_nonneg (a:=2) (n:=m) (by decide)
    have v := Rat.mul_nonneg q (show (0:Rat) ≤ N m x by grind)
    unfold a fail
    split
    · by_cases e : N m x = 0
      · by_cases b : bills (fun i => N i x) m < (2:Rat)^m
        · have z := budget (fun i => N i x) m m b
          have w := Rat.natCast_le_natCast.mpr (start x)
          have u := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans z
            (show _ ≤ 2*(l:Rat)+(m:Rat)*m by grind)) hp
          specialize cap x
          rw [e] at cap u
          grind
        · grind
      · have w := Rat.natCast_le_natCast.mpr (show 1 ≤ N m x by omega)
        have := Rat.mul_le_mul_of_nonneg_left w q
        grind
    · grind
  have r := P.mono d
  rw [P.scale, P.add, P.scale] at r
  have u := bills_mean P N h m
  have v := (geom P N h m).1
  have w := P.mono (fun x => Rat.natCast_le_natCast.mpr (start x))
  rw [P.const] at w
  unfold mean at v
  unfold a at r
  grind

-- Transport a full mark b. For old tests (including any earlier bill),
-- the new law has exactly the old average. A new count may be smaller
-- than the overlap, with no independence requirement.
def mixed (C : Channel M Q) (f : Y → σ → σ → Rat) :=
  Q.ev (fun y => C.z y * (pair C y).ev (fun u => f y u.1 u.2))

theorem transport (C : Channel M Q) (unit : ∀ b, Q.ev (fun y => C.L y b) = 1)
    (f : σ → Rat) : mixed C (fun _ b _ => f b) = M.ev f := by
  have e := C.swap (fun y b _ => f b * C.L y b)
  simp only [Avg.const, Avg.scale, unit, Rat.mul_one] at e
  unfold mixed pair joint
  simp only [Avg.const, C.cal]
  rw [← e]
  exact Q.congr fun y => M.congr fun b => Rat.mul_comm _ _

theorem ticket_mono (i j n : Nat) (h : i ≤ j) : ticket i n ≤ ticket j n := by
  apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (a:=2) (n:=n) (by decide))
  rw [Rat.mul_comm _ (ticket i n), Rat.mul_comm _ (ticket j n), ticket_shift, ticket_shift]
  exact two_mono (by omega)

theorem residual (C : Channel M Q) (hit : σ → α → Bool)
    (items : σ → List α) (r : Rat) (hr : 0 ≤ r)
    (spread : ∀ b u, u.Sublist (items b) →
        M.ev (fun a => prod (fun x => (16*r) * bit (hit a x)) u) ≤ 3^u.length)
    (gram : ∀ b a, (Q.ev fun y => C.L y b * C.L y a) = r^ov (hit a) (items b))
    (hz : ∀ y, 0 ≤ C.z y)
    (next : Y → σ → σ → Nat) (small : ∀ y b a, next y b a ≤ ov (hit a) (items b)) :
    mixed C (fun y b a => ticket (next y b a) (items b).length) ≤ 1 := by
  refine Rat.le_trans ?_ (roundBound C hit items r hr spread gram)
  apply Q.mono
  intro y
  apply Rat.mul_le_mul_of_nonneg_left _ (hz y)
  apply (pair C y).mono
  exact fun u => ticket_mono _ _ _ (small y u.1 u.2)

-- A node records the history of noise, not the sequence of resampled marks.
-- The first component of a branch pair is the replacement mark.
variable {τ : Type}

def Avg.map (P : Avg α) (f : α → β) : Avg β where
  ev g := P.ev (fun a => g (f a))
  const c := P.const c
  add _ _ := P.add _ _
  scale _ _ := P.scale _ _
  mono h := P.mono fun a => h (f a)

-- The list product without the scale is an inclusion indicator.
theorem pullScale (t : Rat) (b : α → Bool) (u : List α) :
    prod (fun x => t * bit (b x)) u =
    t^u.length * prod (fun x => bit (b x)) u := by
  induction u with
  | nil => simp [prod]
  | cons x xs ih =>
    simp only [prod, ih, List.length_cons, Rat.pow_succ]
    grind

theorem product_nn (b : α → Bool) (u : List α) :
    0 ≤ prod (fun x => bit (b x)) u := by
  induction u with
  | nil => exact (by decide : (0:Rat) ≤ 1)
  | cons x xs ih =>
    apply Rat.mul_nonneg _ ih
    change 0 ≤ bit (b x)
    unfold bit
    split <;> decide

theorem scalePower (k r : Rat) (hr : 0 ≤ r) (h : 16*r ≤ 3*k) (n : Nat) :
    (16*r)^n ≤ 3^n * k^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := Rat.mul_le_mul_of_nonneg_left h
      (Rat.pow_nonneg (a:=16*r) (n:=n) (by grind))
    have b := Rat.mul_le_mul_of_nonneg_left ih (show 0 ≤ 3*k by grind)
    rw [Rat.pow_succ _ n, Rat.pow_succ _ n, Rat.pow_succ _ n]
    grind

theorem fromInclusion (P : Avg σ) (hit : σ → α → Bool) (u : List α)
    (p r k : Rat) (hp : 0 < p) (hr : 0 ≤ r) (pr : p*r = 1) (pk : p*k = 6)
    (inc : k^u.length * P.ev (fun a => prod (fun x => bit (hit a x)) u) ≤ 1) :
    P.ev (fun a => prod (fun x => (16*r) * bit (hit a x)) u) ≤ 3^u.length := by
  have h : 16*r ≤ 3*k := by
    apply Rat.le_of_mul_le_mul_left _ hp
    grind
  have e := P.congr (fun a => pullScale (16*r) (hit a) u)
  rw [e, P.scale]
  have nn := P.pos (fun a => product_nn (hit a) u)
  have a := Rat.mul_le_mul_of_nonneg_left (scalePower k r hr h u.length) nn
  have b := Rat.mul_le_mul_of_nonneg_left inc
    (Rat.pow_nonneg (a:=3) (n:=u.length) (by decide))
  grind

structure Tree (τ Y σ α : Type) where
  noise : Avg Y
  prior : τ → Avg σ
  child : τ → Y → τ
  branch : τ → Y → Avg (σ × σ)
  channel : ∀ s, Channel (prior s) noise
  unit : ∀ s b, noise.ev (fun y => (channel s).L y b) = 1
  -- Marginal after fixing the actual noise, not the observation.
  replace : ∀ s w f, (prior (child s w)).ev f =
    (branch s w).ev (fun u => f u.1)
  -- Two descriptions of the same pair, after integrating out noise.
  pairLaw : ∀ s (g : σ → σ → Rat),
    noise.ev (fun w => (branch s w).ev (fun u => g u.1 u.2)) =
    mixed (channel s) (fun _ b a => g b a)
  items : τ → σ → List α
  hit : τ → σ → α → Bool
  -- Monotonicity restricted to pairs in the support of the coupling.
  support : ∀ s w (f g : σ × σ → Rat),
    (∀ u, (items (child s w) u.1).length ≤ ov (hit s u.2) (items s u.1) →
      f u ≤ g u) → (branch s w).ev f ≤ (branch s w).ev g
  r : Rat
  hr : 0 ≤ r
  density : Rat
  kappa : Rat
  positive : 0 < density
  atMostOne : density ≤ 1
  kpos : 0 < kappa
  reciprocal : density*r = 1
  rate : density*kappa = 6
  inclusion : ∀ s b u, u.Sublist (items s b) →
    kappa^u.length * (prior s).ev (fun a => prod (fun x => bit (hit s a x)) u) ≤ 1
  gram : ∀ s b a, (noise.ev fun y => (channel s).L y b * (channel s).L y a) =
    r^ov (hit s a) (items s b)

namespace Tree
variable (T : Tree τ Y σ α)

def size (s : τ) (b : σ) := (T.items s b).length

theorem spread (s : τ) (b : σ) (u : List α) (hu : u.Sublist (T.items s b)) :
    (T.prior s).ev (fun a => prod (fun x => (16*T.r) * bit (T.hit s a x)) u)
      ≤ 3^u.length :=
  fromInclusion _ _ _ T.density T.r T.kappa T.positive T.hr
    T.reciprocal T.rate (T.inclusion s b u hu)

theorem retain (s : τ) (f : σ → Rat) :
    T.noise.ev (fun w => (T.prior (T.child s w)).ev f) = (T.prior s).ev f := by
  simp only [T.replace]
  exact (T.pairLaw s (fun b _ => f b)).trans (transport (T.channel s) (T.unit s) f)

theorem one (s : τ) :
    T.noise.ev (fun w => (T.prior (T.child s w)).ev
      (fun b => ticket (T.size (T.child s w) b) (T.size s b))) ≤ 1 := by
  let g := fun b a => ticket (ov (T.hit s a) (T.items s b)) (T.size s b)
  have h : mixed (T.channel s) (fun _ b a => g b a) ≤ 1 :=
    roundBound (T.channel s) (T.hit s) (T.items s) T.r T.hr (T.spread s) (T.gram s)
  rw [← T.pairLaw s g] at h
  refine Rat.le_trans (T.noise.mono ?_) h
  intro w
  rw [T.replace]
  apply T.support
  exact fun u hu => ticket_mono _ _ _ hu

-- Generate the noise sequence first, then sample only its terminal mark.
def run (s : τ) : Nat → Avg (List Y × σ)
  | 0 => (T.prior s).map fun b => ([], b)
  | n+1 => (joint T.noise (fun w => run (T.child s w) n)).map
      (fun v => (v.1 :: v.2.1, v.2.2))

theorem run_succ (s : τ) (n : Nat) (f : List Y × σ → Rat) :
    (T.run s (n+1)).ev f = T.noise.ev (fun w =>
      (T.run (T.child s w) n).ev (fun v => f (w :: v.1, v.2))) := by
  rw [run]
  rfl

theorem terminal (s : τ) (n : Nat) (f : σ → Rat) :
    (T.run s n).ev (fun v => f v.2) = (T.prior s).ev f := by
  induction n generalizing s with
  | zero => rw [run]; rfl
  | succ n ih =>
    rw [run_succ]
    exact (T.noise.congr fun w => ih (T.child s w)).trans (T.retain s f)

-- Arbitrary tests of the terminal mark and the first k noise values.
theorem prefixLaw (s : τ) (k n : Nat) (f : List Y → σ → Rat) :
    (T.run s (k+n)).ev (fun v => f (v.1.take k) v.2) =
    (T.run s k).ev (fun v => f v.1 v.2) := by
  induction k generalizing s f with
  | zero =>
    simp only [Nat.zero_add, List.take_zero]
    rw [T.terminal s n (f [])]
    rw [run]
    rfl
  | succ k ih =>
    rw [Nat.succ_add, run_succ, run_succ]
    apply T.noise.congr
    intro w
    simpa only [List.take_succ_cons] using ih (T.child s w) (fun l b => f (w::l) b)

-- Beyond the horizon the count is zero. Every prefix uses the SAME mark.
def count (s : τ) : Nat → List Y × σ → Nat
  | 0, v => T.size s v.2
  | _+1, ([], _) => 0
  | i+1, (w::ws, b) => count (T.child s w) i (ws,b)

theorem zeroTicket (n : Nat) : ticket 0 n ≤ 1 := by
  have h := two_mono (Nat.zero_le n)
  apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (a:=2) (n:=n) (by decide))
  rw [Rat.mul_comm _ (ticket _ _), ticket_shift, Rat.mul_one]
  exact h

theorem allBills (s : τ) (n : Nat) : Good (T.run s n) (T.count s) := by
  induction n generalizing s with
  | zero =>
    intro i
    rw [run]
    change (T.prior s).ev (fun b => ticket (T.count s (i+1) ([], b))
      (T.count s i ([], b))) ≤ 1
    refine Rat.le_trans ((T.prior s).mono (g := fun _ => 1) ?_) ?_
    · intro b
      rw [count]
      exact zeroTicket _
    · rw [Avg.const]; exact Rat.le_refl
  | succ n ih =>
    intro i
    rw [run_succ]
    cases i with
    | zero =>
      refine Rat.le_trans ((show ∀ {a b : Rat}, a = b → a ≤ b by intros; grind) ?_) (T.one s)
      apply T.noise.congr
      intro w
      exact T.terminal (T.child s w) n
        (fun b => ticket (T.size (T.child s w) b) (T.size s b))
    | succ i =>
      have h := T.noise.mono (f := fun w => (T.run (T.child s w) n).ev
        (fun v => ticket (T.count (T.child s w) (i+1) v) (T.count (T.child s w) i v)))
        (g := fun _ => 1) (fun w => ih (T.child s w) i)
      rw [Avg.const] at h
      exact h

-- A single conclusion for the two estimates at an arbitrary finite horizon.
-- Multiplying by 2^n keeps the bound division-free.
theorem finiteResult (s : τ) (n l : Nat) (p : Rat) (hp : 0 ≤ p)
    (start : ∀ b, T.size s b ≤ l)
    (cost : List Y × σ → Rat)
    (cap : ∀ v, cost v ≤ p * total (fun i => (T.count s i v : Rat)) n +
      (T.count s n v : Rat)) :
    let a := (T.prior s).ev (fun b => (T.size s b : Rat))
    (2:Rat)^n * (T.run s n).ev cost ≤ (2^n * (2*p) + 1) * a ∧
    (2:Rat)^n * (T.run s n).ev (fun v => fail (cost v)
      (p * (2*(l:Rat) + (n:Rat)*n))) ≤ (l:Rat) + n := by
  have good := T.allBills s n
  constructor
  · have h := expense _ _ good n cost p hp cap
    have g := (geom _ _ good n).1
    have e : mean (T.run s n) (T.count s) 0 =
        (T.prior s).ev (fun b => (T.size s b : Rat)) :=
      T.terminal s n (fun b => (T.size s b : Rat))
    have q := Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (a:=2) (n:=n) (by decide))
    rw [e] at g q
    grind
  · exact tail _ _ good n l cost p hp (fun v => start v.2) cap

-- Specialize the threshold without rounding the rational cost upward.
theorem tail18 (s : τ) (n l : Nat) (p : Rat) (hp : 0 ≤ p)
    (small : n*n ≤ l) (start : ∀ b, T.size s b ≤ l)
    (cost : List Y × σ → Rat)
    (cap : ∀ v, cost v ≤ p * total (fun i => (T.count s i v : Rat)) n +
      (T.count s n v : Rat)) :
    (2:Rat)^n * (T.run s n).ev (fun v => fail (cost v) (3*p*(l:Rat))) ≤
      (l:Rat) + n := by
  have bound := (T.finiteResult s n l p hp start cost cap).2
  have h : (n:Rat)*n ≤ (l:Rat) := by
    have h' := Rat.natCast_le_natCast.mpr small
    simpa using h'
  have diff := Rat.mul_le_mul_of_nonneg_left h hp
  refine Rat.le_trans ?_ bound
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.pow_nonneg (by decide))
  apply Avg.mono
  intro v
  unfold fail
  split <;> split <;> grind

end Tree

-- For a fixed actual noise value, dominance of the new inclusion
-- indicator by the old one on the supported pairs transfers spread.
theorem spreadStep (P R : Avg σ) (B : Avg (σ × σ))
    (oldLaw : ∀ f, B.ev (fun u => f u.2) = P.ev f)
    (newLaw : ∀ f, B.ev (fun u => f u.1) = R.ev f)
    (allowed : σ × σ → Prop)
    (onPairs : ∀ f g, (∀ u, allowed u → f u ≤ g u) → B.ev f ≤ B.ev g)
    (old new : σ → Bool) (inc : ∀ u, allowed u → new u.1 = true → old u.2 = true)
    (q : Rat) (spread : P.ev (fun a => bit (old a)) ≤ q) :
    R.ev (fun b => bit (new b)) ≤ q := by
  rw [← newLaw]
  rw [← oldLaw] at spread
  refine Rat.le_trans (onPairs _ _ ?_) spread
  intro u hu
  cases e : new u.1 with
  | false => cases old u.2 <;> decide
  | true => rw [inc u hu e]; exact Rat.le_refl

-- The right endpoint of the uniform-cost interval. The empty-history
-- successor case is only padding for inputs shorter than the horizon.
def endpoint (hit : Y → α → Bool) (p : Rat) (x : α) : Nat → List Y → Rat
  | 0, _ => 1
  | _+1, [] => 0
  | n+1, w::ws =>
    if hit w x then p else p + (1-p)*endpoint hit p x n ws

theorem endpoint_nn (hit : Y → α → Bool) (p : Rat) (hp : 0 ≤ p) (hu : p ≤ 1)
    (x : α) (n : Nat) (ws : List Y) : 0 ≤ endpoint hit p x n ws := by
  induction n generalizing ws with
  | zero => rw [endpoint]; decide
  | succ n ih =>
    cases ws with
    | nil => rw [endpoint]; decide
    | cons w ws =>
      have := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (ih ws)
      rw [endpoint]
      split <;> grind

def price (hit : Y → α → Bool) (p : Rat) (n : Nat) (ws : List Y) (xs : List α) :=
  (xs.map (fun x => endpoint hit p x n ws)).sum

theorem price_step (hit : Y → α → Bool) (p : Rat) (hp : 0 ≤ p) (hu : p ≤ 1)
    (n : Nat) (w : Y) (ws : List Y) (xs : List α) :
    price hit p (n+1) (w::ws) xs ≤ p * (xs.length : Rat) +
      price hit p n ws (xs.filter fun x => !(hit w x)) := by
  induction xs with
  | nil => simp [price]; grind
  | cons x xs ih =>
    have := Rat.mul_nonneg hp (endpoint_nn hit p hp hu x n ws)
    unfold price at *
    simp only [endpoint] at ih
    cases e : hit w x <;>
      simp only [List.filter_cons, List.map_cons, List.sum_cons, List.length_cons,
        endpoint, e, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] <;>
      grind

theorem total_head (f : Nat → Rat) (n : Nat) :
    total f (n+1) = f 0 + total (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [total]; grind
  | succ n ih =>
    rw [total, ih, show total (fun i => f (i+1)) (n+1) = total (fun i => f (i+1)) n + f (n+1) from rfl]
    grind

namespace Tree
variable (T : Tree τ Y σ α)

def upperCost (hit : Y → α → Bool) (s : τ) (p : Rat) (n : Nat) (v : List Y × σ) :=
  price hit p n v.1 (T.items s v.2)

theorem firstHit (hit : Y → α → Bool)
    (keep : ∀ s w b, T.items (T.child s w) b =
      (T.items s b).filter (fun x => !(hit w x)))
    (p : Rat) (hp : 0 ≤ p) (hu : p ≤ 1) (s : τ) (n : Nat) (v : List Y × σ) :
    T.upperCost hit s p n v ≤ p * total (fun i => (T.count s i v : Rat)) n +
      (T.count s n v : Rat) := by
  obtain ⟨ws,b⟩ := v
  induction n generalizing ws s with
  | zero =>
    simp only [upperCost, price, endpoint, total, count, size]
    induction T.items s b with
    | nil => simp; grind
    | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; grind
  | succ n ih =>
    rw [total_head]
    cases ws with
    | nil =>
      have z : total (fun i => (T.count s (i+1) ([], b) : Rat)) n = 0 := by
        clear ih
        induction n with
        | zero => rfl
        | succ n ihn => rw [total, ihn, count]; grind
      rw [z, count, count]
      have nn := Rat.mul_nonneg hp (show (0:Rat) ≤ T.size s b by grind)
      unfold upperCost price
      simp only [endpoint]
      have zeroes : ∀ l : List α, (l.map (fun _ => (0:Rat))).sum = 0 := by
        intro l
        induction l <;> simp_all only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, Rat.zero_add]
      rw [zeroes]
      grind
    | cons w ws =>
      specialize ih (T.child s w) ws
      simp only [upperCost, keep] at ih
      have h := price_step hit p hp hu n w ws (T.items s b)
      change price hit p (n+1) (w::ws) (T.items s b) ≤
        p * ((T.size s b : Rat) + total (fun i => (T.count (T.child s w) i (ws,b) : Rat)) n) +
          (T.count (T.child s w) n (ws,b) : Rat)
      unfold size
      grind

theorem priceMean (hit : Y → α → Bool)
    (keep : ∀ s w b, T.items (T.child s w) b =
      (T.items s b).filter (fun x => !(hit w x)))
    (s : τ) (n : Nat) (p k : Rat) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hk : 0 < k) (pk : p*k = 6) :
    let a := (T.prior s).ev (fun b => (T.size s b : Rat))
    (2:Rat)^n * k * (T.run s n).ev (T.upperCost hit s p n) ≤ (2^n * 12 + k) * a := by
  have cap := T.firstHit hit keep p hp hu s n
  have good := T.allBills s n
  have h := expense _ _ good n _ p hp cap
  have g := (geom _ _ good n).1
  have e : mean (T.run s n) (T.count s) 0 =
      (T.prior s).ev (fun b => (T.size s b : Rat)) :=
    T.terminal s n (fun b => (T.size s b : Rat))
  have q := Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (a:=2) (n:=n) (by decide))
  rw [e] at g q
  have m : (2:Rat)^n * (T.run s n).ev (T.upperCost hit s p n) ≤
      (2^n * (2*p) + 1) * (T.prior s).ev (fun b => (T.size s b : Rat)) := by grind
  have u := Rat.mul_le_mul_of_nonneg_left m (show 0 ≤ k by grind)
  dsimp only
  grind

-- A finite surrogate: price the terminal edge at first-hit upper endpoints.
-- No pointwise cost inequality is required of the caller.
theorem priceResult (hit : Y → α → Bool)
    (keep : ∀ s w b, T.items (T.child s w) b =
      (T.items s b).filter (fun x => !(hit w x)))
    (s : τ) (n l : Nat) (small : n*n ≤ l) (start : ∀ b, T.size s b ≤ l)
    (p k : Rat) (hp : 0 ≤ p) (hu : p ≤ 1) (hk : 0 < k) (pk : p*k = 6) :
    let a := (T.prior s).ev (fun b => (T.size s b : Rat))
    let C := T.upperCost hit s p n
    (2:Rat)^n * k * (T.run s n).ev C ≤ (2^n * 12 + k) * a ∧
    (2:Rat)^n * (T.run s n).ev (fun v => fail (k * C v) (18*(l:Rat))) ≤
      (l:Rat) + n := by
  have cap := T.firstHit hit keep p hp hu s n
  have a := T.priceMean hit keep s n p k hp hu hk pk
  have b := T.tail18 s n l p hp small start _ cap
  dsimp only
  constructor
  · exact a
  · refine Rat.le_trans ?_ b
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.pow_nonneg (by decide))
    apply Avg.mono
    intro v
    unfold fail
    split <;> split <;> try grind
    rename_i h1 h2
    have eq : k * (3*p*(l:Rat)) = 18*(l:Rat) := by grind
    have := Rat.mul_le_mul_of_nonneg_left (show T.upperCost hit s p n v ≤ 3*p*(l:Rat) by grind) (show 0 ≤ k by grind)
    rw [eq] at this
    grind

-- Both the likelihood and the price use the same density here.
theorem linkedResult (hit : Y → α → Bool)
    (keep : ∀ s w b, T.items (T.child s w) b =
      (T.items s b).filter (fun x => !(hit w x)))
    (s : τ) (n l : Nat) (small : n*n ≤ l) (start : ∀ b, T.size s b ≤ l) :
    let a := (T.prior s).ev (fun b => (T.size s b : Rat))
    let C := T.upperCost hit s T.density n
    (2:Rat)^n * T.kappa * (T.run s n).ev C ≤ (2^n * 12 + T.kappa) * a ∧
    (2:Rat)^n * (T.run s n).ev (fun v => fail (T.kappa * C v) (18*(l:Rat))) ≤
      (l:Rat) + n :=
  T.priceResult hit keep s n l small start T.density T.kappa
    (by have := T.positive; grind) T.atMostOne T.kpos T.rate

end Tree

-- Minimum over an explicitly nonempty enumeration. Labels may repeat.
def cheapest (f : σ → Rat) (b : σ) : List σ → Rat
  | [] => f b
  | c :: cs => if f c < cheapest f b cs then f c else cheapest f b cs

theorem cheapest_spec (f : σ → Rat) (b : σ) (cs : List σ) :
    (∃ x ∈ b :: cs, cheapest f b cs = f x) ∧
    ∀ x ∈ b :: cs, cheapest f b cs ≤ f x := by
  induction cs with
  | nil => simp [cheapest]
  | cons c cs ih =>
    obtain ⟨⟨x,hx,ex⟩,lo⟩ := ih
    rw [cheapest]
    split
    · refine ⟨⟨c, by simp, rfl⟩, ?_⟩
      intro y hy
      by_cases h : y = c
      · subst y; exact Rat.le_refl
      have m : y ∈ b :: cs := by simp at hy ⊢; grind
      have := lo y m
      grind
    · refine ⟨⟨x, by simp at hx ⊢; grind, ex⟩, ?_⟩
      intro y hy
      by_cases h : y = c
      · grind
      exact lo y (by simp at hy ⊢; grind)

-- No marks, states or posteriors occur in this noise average.
def iid (Q : Avg Y) : Nat → Avg (List Y)
  | 0 => Q.map (fun _ => [])
  | n+1 => (joint Q (fun _ => iid Q n)).map (fun u => u.1 :: u.2)

namespace Tree
variable (T : Tree τ Y σ α)

theorem noiseLaw (s : τ) (n : Nat) (f : List Y → Rat) :
    (T.run s n).ev (fun v => f v.1) = (iid T.noise n).ev f := by
  induction n generalizing s f with
  | zero =>
    rw [run, iid]
    exact ((T.prior s).const (f [])).trans (T.noise.const (f [])).symm
  | succ n ih =>
    rw [run_succ, iid]
    exact T.noise.congr fun w => ih (T.child s w) (fun ws => f (w::ws))

def minPrice (hit : Y → α → Bool) (s : τ) (n : Nat)
    (b : σ) (cs : List σ) (ws : List Y) : Rat :=
  cheapest (fun x => price hit T.density n ws (T.items s x)) b cs

theorem min_le (hit : Y → α → Bool) (s : τ) (n : Nat)
    (b : σ) (cs : List σ) (covers : ∀ x, x ∈ b :: cs) (v : List Y × σ) :
    T.minPrice hit s n b cs v.1 ≤ T.upperCost hit s T.density n v :=
  (cheapest_spec (fun x => price hit T.density n v.1 (T.items s x)) b cs).2 v.2 (covers v.2)

theorem minimumMean (hit : Y → α → Bool)
    (keep : ∀ s w b, T.items (T.child s w) b =
      (T.items s b).filter (fun x => !(hit w x)))
    (s : τ) (n : Nat) (b : σ) (cs : List σ) (covers : ∀ x, x ∈ b :: cs) :
    (2:Rat)^n * T.kappa * (iid T.noise n).ev (T.minPrice hit s n b cs) ≤
      (2^n * 12 + T.kappa) * (T.prior s).ev (fun x => (T.size s x : Rat)) := by
  rw [← T.noiseLaw s]
  refine Rat.le_trans ?_ (T.priceMean hit keep s n T.density T.kappa
    (by have := T.positive; grind) T.atMostOne T.kpos T.rate)
  exact Rat.mul_le_mul_of_nonneg_left
    ((T.run s n).mono (T.min_le hit s n b cs covers))
    (Rat.mul_nonneg (Rat.pow_nonneg (by decide)) (by have := T.kpos; grind))

theorem minimumTail (hit : Y → α → Bool)
    (keep : ∀ s w b, T.items (T.child s w) b =
      (T.items s b).filter (fun x => !(hit w x)))
    (s : τ) (n l : Nat) (small : n*n ≤ l) (start : ∀ x, T.size s x ≤ l)
    (b : σ) (cs : List σ) (covers : ∀ x, x ∈ b :: cs) :
    (2:Rat)^n * (iid T.noise n).ev
      (fun ws => fail (T.kappa * T.minPrice hit s n b cs ws) (18*(l:Rat))) ≤
      (l:Rat) + n := by
  rw [← T.noiseLaw s]
  refine Rat.le_trans ?_ (T.linkedResult hit keep s n l small start).2
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.pow_nonneg (by decide))
  apply Avg.mono
  intro v
  have h := Rat.mul_le_mul_of_nonneg_left (T.min_le hit s n b cs covers v)
    (show 0 ≤ T.kappa by have := T.kpos; grind)
  unfold fail
  split <;> split <;> grind
end Tree

#check Tree.minimumMean
#check Tree.minimumTail
#print axioms cheapest_spec
#print axioms Tree.noiseLaw
#print axioms Tree.min_le
#print axioms Tree.minimumMean
#print axioms Tree.minimumTail
#check Tree.linkedResult
#print axioms pullScale
#print axioms product_nn
#print axioms scalePower
#print axioms fromInclusion
#print axioms Tree.spread
#print axioms Tree.linkedResult
#print axioms endpoint_nn
#print axioms price_step
#print axioms Tree.firstHit
#print axioms Tree.priceMean
#print axioms Tree.priceResult
#print axioms expand
#print axioms double
#print axioms contraction
#print axioms roundBound
#print axioms transport
#print axioms residual
#print axioms lower
#print axioms half
#print axioms geom
#print axioms expense
#print axioms budget
#print axioms tail
#print axioms Tree.retain
#print axioms Tree.one
#print axioms Tree.terminal
#print axioms Tree.prefixLaw
#print axioms Tree.allBills
#print axioms Tree.finiteResult
#print axioms Tree.tail18
#print axioms spreadStep
end Drift
