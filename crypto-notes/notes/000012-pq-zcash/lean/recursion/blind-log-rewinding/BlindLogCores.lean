import Mathlib
/-! Cores of the extraction proof for blind logs. -/
open Finset
namespace Blind

/-! Votes -/
section votes
variable {K : Type} [Field K] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def ev (W : I → J → K) (a : I → K) (b : J → K) : K := ∑ i, ∑ j, a i * W i j * b j

omit [DecidableEq I] [DecidableEq J] in
theorem ev_line (W : I → J → K) (a da : I → K) (b db : J → K) (t : K) :
    ev W (fun i => a i + t * da i) (fun j => b j + t * db j)
      = ev W a b + t * (ev W da b + ev W a db) + t ^ 2 * ev W da db := by
  simp only [ev, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq I] [DecidableEq J] in
theorem ev_zero_right (W : I → J → K) (a : I → K) : ev W a (fun _ => 0) = 0 := by simp [ev]
omit [DecidableEq I] [DecidableEq J] in
theorem ev_zero_left (W : I → J → K) (b : J → K) : ev W (fun _ => 0) b = 0 := by simp [ev]

omit [DecidableEq J] in
theorem ev_unit_left (W : I → J → K) (i : I) (b : J → K) :
    ev W (Pi.single i 1) b = ∑ j, W i j * b j := by
  unfold ev
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

omit [DecidableEq I] in
theorem ev_unit_right (W : I → J → K) (a : I → K) (j : J) :
    ev W a (Pi.single j 1) = ∑ i, a i * W i j := by
  unfold ev
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

theorem ev_unit (W : I → J → K) (i : I) (j : J) :
    ev W (Pi.single i 1) (Pi.single j 1) = W i j := by
  rw [ev_unit_left, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

omit [DecidableEq J] in
/-- First stage: a draw with error err votes the entry of W b plus err / t. -/
theorem vote1 (W : I → J → K) (a : I → K) (b : J → K) (i : I) (t err : K) (ht : t ≠ 0) :
    (ev W (fun k => a k + t * (Pi.single i 1 : I → K) k) b + err - ev W a b) / t
      = (∑ j, W i j * b j) + err / t := by
  have h := ev_line W a (Pi.single i 1) b (fun _ => 0) t
  simp only [mul_zero, add_zero, ev_zero_right, ev_unit_left] at h
  rw [h]; field_simp; ring

omit [DecidableEq I] in
/-- Second stage. -/
theorem vote2 (W : I → J → K) (a : I → K) (b : J → K) (j : J) (t err : K) (ht : t ≠ 0) :
    (ev W a (fun k => b k + t * (Pi.single j 1 : J → K) k) + err - ev W a b) / t
      = (∑ i, a i * W i j) + err / t := by
  have h := ev_line W a (fun _ => 0) b (Pi.single j 1) t
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, ev_zero_left,
    ev_unit_right] at h
  rw [h]; field_simp; ring

/-- Third stage, with the right results of the first two. -/
theorem vote3 (W : I → J → K) (a : I → K) (b : J → K) (i : I) (j : J) (t err : K) (ht : t ≠ 0) :
    (ev W (fun k => a k + t * (Pi.single i 1 : I → K) k)
        (fun k => b k + t * (Pi.single j 1 : J → K) k) + err - ev W a b
        - t * ((∑ k, W i k * b k) + ∑ k, a k * W k j)) / t ^ 2 = W i j + err / t ^ 2 := by
  rw [ev_line, ev_unit, ev_unit_left, ev_unit_right]; field_simp; ring

/-- Two false votes agree for at most one place of the run, exponent 1, any field. -/
theorem one_place1 (e1 e2 u v x x' : K) (he : e1 ≠ 0) (huv : u ≠ v)
    (h : e1 * (v - x) = e2 * (u - x)) (h' : e1 * (v - x') = e2 * (u - x')) : x = x' := by
  by_contra hx
  have h1 : (e2 - e1) * (x - x') = 0 := by linear_combination h - h'
  have h2 : e2 = e1 := by
    rcases mul_eq_zero.1 h1 with q | q
    · exact sub_eq_zero.1 q
    · exact absurd (sub_eq_zero.1 q) hx
  rw [h2] at h
  have h3 : e1 * (v - u) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with q | q
  · exact he q
  · exact huv (sub_eq_zero.1 q).symm

/-- Exponent 2, characteristic 2. -/
theorem one_place2 [CharP K 2] (e1 e2 u v x x' : K) (he : e1 ≠ 0) (huv : u ≠ v)
    (h : e1 * (v - x) ^ 2 = e2 * (u - x) ^ 2) (h' : e1 * (v - x') ^ 2 = e2 * (u - x') ^ 2) :
    x = x' := by
  have two : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have sq : ∀ a b : K, (a - b) ^ 2 = a ^ 2 - b ^ 2 := fun a b => by
    linear_combination (b ^ 2 - a * b) * two
  have inj : ∀ a b : K, a ^ 2 = b ^ 2 → a = b := fun a b q => by
    have : (a - b) ^ 2 = 0 := by rw [sq, q, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this)
  rw [sq, sq] at h h'
  exact inj _ _ (one_place1 e1 e2 (u ^ 2) (v ^ 2) _ _ he (fun q => huv (inj _ _ q)) h h')
end votes

/-! Held sites -/
theorem held_sum {R S : Type} [Fintype R] [Fintype S] (pr cost : R → ℝ) (held : S → R → Prop)
    [∀ s r, Decidable (held s r)] (N : ℕ) (hp : ∀ r, 0 ≤ pr r) (hc : ∀ r, 0 ≤ cost r)
    (hN : ∀ r, (univ.filter fun s => held s r).card ≤ N) :
    ∑ s, ∑ r, pr r * (if held s r then cost r else 0) ≤ N * ∑ r, pr r * cost r := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h1 : ((univ.filter fun s => held s r).card : ℝ) ≤ N := by exact_mod_cast hN r
  have := mul_nonneg (hp r) (hc r)
  nlinarith

/-! Exchange count -/
section exch
variable {D : Type} [Fintype D] (mu : D → ℝ) (tr : D → Prop) [DecidablePred tr]

/-- Mean of f over L independent draws. -/
def Ex : ℕ → (List D → ℝ) → ℝ
  | 0, f => f []
  | L + 1, f => ∑ d, mu d * Ex L (fun l => f (d :: l))

/-- Draws paid while fewer than k earlier draws are true. -/
def paid : ℕ → List D → ℝ
  | _, [] => 0
  | 0, _ :: _ => 0
  | k + 1, d :: l => 1 + (if tr d then paid k l else paid (k + 1) l)

theorem Ex_add_const (h1 : ∑ d, mu d = 1) (L : ℕ) (c : ℝ) (f : List D → ℝ) :
    Ex mu L (fun l => c + f l) = c + Ex mu L f := by
  induction L generalizing f with
  | zero => rfl
  | succ L ih =>
    simp only [Ex, ih, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]

theorem Ex_zero (L : ℕ) : Ex mu L (fun _ => 0) = 0 := by
  induction L with
  | zero => rfl
  | succ L ih => simp [Ex, ih]

theorem exchange (h0 : ∀ d, 0 ≤ mu d) (h1 : ∑ d, mu d = 1) (L k : ℕ) :
    (∑ d, if tr d then mu d else 0) * Ex mu L (paid tr k) ≤ k := by
  set th := ∑ d, if tr d then mu d else 0 with hth
  induction L generalizing k with
  | zero => cases k <;> simp [Ex, paid]; positivity
  | succ L ih =>
    cases k with
    | zero => simp [Ex, paid, Ex_zero]
    | succ k =>
      have key : ∀ d, th * (mu d * Ex mu L (fun l => paid tr (k + 1) (d :: l)))
          ≤ mu d * (th + (k + 1)) - (if tr d then mu d else 0) := by
        intro d
        by_cases hd : tr d
        · have e : (fun l => paid tr (k + 1) (d :: l)) = fun l => 1 + paid tr k l := by
            funext l; simp [paid, hd]
          rw [e, Ex_add_const mu h1]; simp only [hd, ite_true]
          have := mul_le_mul_of_nonneg_left (ih k) (h0 d)
          nlinarith
        · have e : (fun l => paid tr (k + 1) (d :: l)) = fun l => 1 + paid tr (k + 1) l := by
            funext l; simp [paid, hd]
          rw [e, Ex_add_const mu h1]; simp only [hd, ite_false]
          have := mul_le_mul_of_nonneg_left (ih (k + 1)) (h0 d)
          push_cast at this
          nlinarith
      calc th * Ex mu (L + 1) (paid tr (k + 1))
          = ∑ d, th * (mu d * Ex mu L (fun l => paid tr (k + 1) (d :: l))) := by
            simp only [Ex, Finset.mul_sum]
        _ ≤ ∑ d, (mu d * (th + (k + 1)) - (if tr d then mu d else 0)) :=
            Finset.sum_le_sum fun d _ => key d
        _ = ((k + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, ← hth]; push_cast; ring

theorem two_draws (h0 : ∀ d, 0 ≤ mu d) (h1 : ∑ d, mu d = 1) (L : ℕ) :
    (∑ d, if tr d then mu d else 0) * Ex mu L (paid tr 2) ≤ 2 := by
  simpa using exchange mu tr h0 h1 L 2
end exch

/-! Top-down induction -/
section walk
variable {U Wd : Type} (top : U → Prop) (read : U → Wd) (child : Wd → U → Prop)

inductive Reach : U → Prop
  | top {u} : top u → Reach u
  | step {u v} : Reach u → child (read u) v → Reach v

/-- Compliance: a valid word all of whose children comply (a finite derivation). -/
inductive Comp (valid : U → Wd → Prop) : U → Prop
  | mk {u} : valid u (read u) → (∀ v, child (read u) v → Comp valid v) → Comp valid u

theorem complies (valid : U → Wd → Prop) (time : U → ℕ)
    (hfall : ∀ u v, valid u (read u) → child (read u) v → time v < time u)
    (hall : ∀ u, Reach top read child u → valid u (read u)) :
    ∀ u, Reach top read child u → Comp read child valid u := by
  intro u
  induction hn : time u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    intro h
    refine Comp.mk (hall u h) fun v hv => ?_
    exact ih (time v) (hn ▸ hfall u v (hall u h) hv) v rfl (Reach.step h hv)
end walk

/-! Mass of an event on a finite space of extended runs -/
section mass
open Classical
variable {R : Type} [Fintype R]

noncomputable def Pr (pr : R → ℝ) (E : R → Prop) : ℝ := ∑ r, pr r * (if E r then 1 else 0)

end mass

/-! The exchange count with costs -/
section cost
variable {D : Type} [Fintype D] (mu : D → ℝ) (tr : D → Prop) [DecidablePred tr] (c : D → ℝ)

def paidC : ℕ → List D → ℝ
  | _, [] => 0
  | 0, _ :: _ => 0
  | k + 1, d :: l => c d + (if tr d then paidC k l else paidC (k + 1) l)

theorem exchange_cost (h0 : ∀ d, 0 ≤ mu d) (h1 : ∑ d, mu d = 1) (hc : ∀ d, 0 ≤ c d) (L k : ℕ) :
    (∑ d, if tr d then mu d else 0) * Ex mu L (paidC tr c k) ≤ k * ∑ d, mu d * c d := by
  set th := ∑ d, if tr d then mu d else 0 with hth
  set C := ∑ d, mu d * c d with hC
  have C0 : 0 ≤ C := Finset.sum_nonneg fun d _ => mul_nonneg (h0 d) (hc d)
  induction L generalizing k with
  | zero => cases k <;> simp [Ex, paidC]; positivity
  | succ L ih =>
    cases k with
    | zero => simp [Ex, paidC, Ex_zero]
    | succ k =>
      have key : ∀ d, th * (mu d * Ex mu L (fun l => paidC tr c (k + 1) (d :: l)))
          ≤ th * (mu d * c d) + mu d * ((k + 1) * C) - (if tr d then mu d else 0) * C := by
        intro d
        by_cases hd : tr d
        · have e : (fun l => paidC tr c (k + 1) (d :: l)) = fun l => c d + paidC tr c k l := by
            funext l; simp [paidC, hd]
          rw [e, Ex_add_const mu h1]; simp only [hd, ite_true]
          have := mul_le_mul_of_nonneg_left (ih k) (h0 d)
          nlinarith
        · have e : (fun l => paidC tr c (k + 1) (d :: l))
              = fun l => c d + paidC tr c (k + 1) l := by
            funext l; simp [paidC, hd]
          rw [e, Ex_add_const mu h1]; simp only [hd, ite_false]
          have := mul_le_mul_of_nonneg_left (ih (k + 1)) (h0 d)
          push_cast at this
          nlinarith
      calc th * Ex mu (L + 1) (paidC tr c (k + 1))
          = ∑ d, th * (mu d * Ex mu L (fun l => paidC tr c (k + 1) (d :: l))) := by
            simp only [Ex, Finset.mul_sum]
        _ ≤ ∑ d, (th * (mu d * c d) + mu d * ((k + 1) * C) - (if tr d then mu d else 0) * C) :=
            Finset.sum_le_sum fun d _ => key d
        _ = ((k + 1 : ℕ) : ℝ) * C := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
              ← Finset.sum_mul, h1, ← hth, ← hC]; push_cast; ring
end cost

#print axioms exchange_cost
#print axioms one_place2
#print axioms vote3
#print axioms complies
end Blind
