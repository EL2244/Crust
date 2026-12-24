import Ml87.Glaze.Joined.Proof.Engine.Masks
import Ml87.Glaze.Joined.Proof.Engine.Drawn
-- A copy of `Glaze.Joined.Proof.Engine.Valued` at the constants of ML-DSA-87.
/-! # The pool in a session of the engine: the true value of a coin -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Sign Fresh Finset
open Moulin (Fp)
attribute [local irreducible] combIntegers shortComb

/-! ## The comb as a polynomial in signs -/
section Comb
variable (c s : ℕ → Fp)
/-- The polynomial in the first `k` signs whose coefficients stand from `T` on. -/
def full : ℕ → ℕ → Fp
  | 0, T => c T
  | k + 1, T => full k T + s k * full k (2 ^ k + T)
theorem full_eq (k T : ℕ) :
    full c s k T = ∑ S ∈ range (2 ^ k), c (S + T) * ∏ i ∈ range k, if S.testBit i then s i else 1 := by
  induction k generalizing T with
  | zero => simp [full]
  | succ k ih =>
    rw [full, ih, ih, pow_succ', two_mul, sum_range_add, mul_sum]
    refine congrArg₂ _ (sum_congr rfl fun S hS => ?_) (sum_congr rfl fun S hS => ?_)
    · rw [prod_range_succ, Nat.testBit_lt_two_pow (mem_range.1 hS)]; simp
    · have low : (∏ i ∈ range k, if (2 ^ k + S).testBit i then s i else 1) = ∏ i ∈ range k, if S.testBit i then s i else 1 :=
        prod_congr rfl fun i hi => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hi)]
      rw [prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (mem_range.1 hS), low,
        show 2 ^ k + S + T = S + (2 ^ k + T) by ring]
      simp only [Bool.not_false, if_true]; ring
theorem full_one (k T : ℕ) : full (fun _ => 1) s k T = ∏ i ∈ range k, (1 + s i) := by
  induction k generalizing T with
  | zero => simp [full]
  | succ k ih => rw [full, ih, ih, prod_range_succ]; ring
theorem two_ne : (2 : Fp) ≠ 0 := by decide
/-- On the signs of an index the polynomial is the table at this index. -/
theorem full_table (m : ℕ) (T : ℕ → Fp) (J : ℕ) (hJ : J < 2 ^ m) (hs : ∀ i < m, s i = if J.testBit i then 1 else -1) :
    full (fun S => (2 ^ m)⁻¹ * ∑ J ∈ range (2 ^ m), T J * ∏ i ∈ range m, if S.testBit i ∧ ¬ J.testBit i then -1 else 1) s m 0 = T J := by
  have inner (J' : ℕ) : ∑ S ∈ range (2 ^ m), (∏ i ∈ range m, if S.testBit i ∧ ¬ J'.testBit i then (-1 : Fp) else 1) *
      (∏ i ∈ range m, if S.testBit i then s i else 1) = ∏ i ∈ range m, (1 + if J'.testBit i then s i else -s i) := by
    rw [← full_one _ m 0, full_eq]
    refine sum_congr rfl fun S _ => ?_
    rw [one_mul, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by cases S.testBit i <;> cases J'.testBit i <;> simp
  have own : ∏ i ∈ range m, (1 + if J.testBit i then s i else -s i) = 2 ^ m := by
    rw [prod_congr rfl (g := fun _ => 2) fun i hi => by rw [hs i (mem_range.1 hi)]; cases J.testBit i <;> simp <;> norm_num]
    simp
  have other (J' : ℕ) (h' : J' ∈ range (2 ^ m)) (ne : J' ≠ J) : ∏ i ∈ range m, (1 + if J'.testBit i then s i else -s i) = 0 := by
    obtain ⟨i, hi⟩ := not_forall.1 (mt Nat.eq_of_testBit_eq ne)
    have lt : i < m := by
      by_contra h
      have : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 h)
      rw [Nat.testBit_lt_two_pow (hJ.trans_le this), Nat.testBit_lt_two_pow ((mem_range.1 h').trans_le this)] at hi
      exact hi rfl
    refine prod_eq_zero (mem_range.2 lt) ?_
    rw [hs i lt]
    revert hi
    cases J.testBit i <;> cases J'.testBit i <;> simp
  have hm : (2 : Fp) ^ m ≠ 0 := pow_ne_zero _ two_ne
  rw [full_eq]
  simp only [add_zero, mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, inner]
  rw [sum_eq_single_of_mem J (mem_range.2 hJ) fun J' h' ne => by rw [other J' h' ne, mul_zero], own]
  field_simp
end Comb
theorem testBit_index (w : Bool) : ∀ (z : Fin (6 + w.toNat) → Bool) (i : Fin (6 + w.toNat)), (∑ i, if z i then 2 ^ i.val else 0).testBit i = z i := by
  cases w <;> decide +kernel

/-! ## Leading ones -/
/-- The count of leading ones, with `top` added if all bits are one. -/
def lead (top : Fp) : List Bool → Fp
  | [] => top
  | b :: l => if b then 1 + lead top l else 0
theorem lead_eq (top : Fp) (l : List Bool) :
    lead top l = if (l.takeWhile id).length < l.length then ((l.takeWhile id).length : Fp) else l.length + top := by
  induction l with
  | nil => simp [lead]
  | cons b l ih =>
    cases b
    · simp [lead]
    · simp only [lead, ih, List.takeWhile_cons, id, if_true, List.length_cons, Nat.add_lt_add_iff_right]
      split_ifs <;> push_cast <;> ring
theorem lead_drop (top : Fp) {l : List Bool} {i j : ℕ} (h : i < l.length) (hj : j = i + 1) :
    lead top (l.drop i) = if l[i] then 1 + lead top (l.drop j) else 0 := by
  rw [List.drop_eq_getElem_cons h, lead, hj]

/-! ## One coin on true values -/
/-- The evaluation keeps products, and each opened value is its value less its twin. -/
structure Exact (n : ℕ) (far : Fp) (w : Bool) (v : Wires) (e : Form →ₗ[Fp] Fp) : Prop where
  one : e 1 = 1
  xx : ∀ y y', Paired n w y y' → e (v.xx y y') = e (v.x y) * e (v.x y')
  t : ∀ s m, Masks n w s m → v.t m = e (v.carried n far w m - v.x m)
namespace Exact
variable {n : ℕ} {far : Fp} {w : Bool} {v : Wires} {e : Form →ₗ[Fp] Fp} (X : Exact n far w v e) {a a' : Sign} {j : ℕ}
include X
theorem both (h : Paired n w (source a) (source a')) : e (v.both a a') = e (v.sign a) * e (v.sign a') := by
  simp only [Wires.both, Wires.sign, map_smul, smul_eq_mul, X.xx _ _ h]; ring
theorem times (s : ℕ) (h : Masks n w s (twin a j)) : e (v.times a j) = e (v.sign a) * e (v.carried n far w (twin a j)) := by
  simp only [Wires.times, Wires.sign, map_smul, map_add, map_sub, smul_eq_mul, X.xx _ _ h.paired, X.t _ _ h]; ring
theorem chain (hn : 3 ≤ n) {l : List Bool} (hl : l.length = n)
    (hb : ∀ i (h : i < l.length), e (v.sign (bit i)) = if l[i] then 1 else -1) :
    ∀ d, d + 2 ≤ n → e (v.chain n far d) = lead (far / (3 * 2 ^ 37) - n) (l.drop (n - 2 - d))
  | 0, _ => by
    have four : (4 : Fp) ≠ 0 := by decide
    have := two_ne
    rw [Nat.sub_zero, lead_drop _ (j := n - 1) (by omega) (by omega), lead_drop _ (j := n) (by omega) (by omega),
      List.drop_eq_nil_of_le hl.le, lead]
    simp only [Wires.chain, map_add, map_smul, smul_eq_mul, X.one, X.both (paired_last hn), hb (n - 2) (by omega),
      hb (n - 1) (by omega)]
    generalize far / (3 * 2 ^ 37) - n = top
    split_ifs <;> field_simp <;> ring
  | d + 1, h => by
    have := two_ne
    have t := X.times (a := bit (n - 3 - d)) (j := 0) d (by simp; omega)
    rw [Wires.carried, show n - 3 - (n - 3 - d) = d by omega, hb _ (by omega)] at t
    rw [show n - 2 - (d + 1) = n - 3 - d by omega, lead_drop _ (j := n - 2 - d) (by omega) (by omega), ← chain hn hl hb d (by omega)]
    simp only [Wires.chain, map_add, map_smul, smul_eq_mul, X.one, t]
    split_ifs <;> field_simp <;> ring
theorem form (T : ℕ) : e (v.form w T) = full (coef w) (fun i => e (v.sign (index i))) 3 T := by
  have b {i j} (h : i < j) (hj : j < 3) := X.both (paired_base h hj)
  have t : e (v.times (index 2) 0) = e (v.sign (index 2)) * e (v.both (index 0) (index 1)) := X.times 0 (by simp)
  have f : e (v.form w T) = e (coef w T • 1 + coef w (T + 1) • v.sign (index 0) + coef w (T + 2) • v.sign (index 1) +
      coef w (T + 3) • v.both (index 0) (index 1) + coef w (T + 4) • v.sign (index 2) + coef w (T + 5) • v.both (index 0) (index 2) +
      coef w (T + 6) • v.both (index 1) (index 2) + coef w (T + 7) • v.times (index 2) 0) := by
    rw [Wires.form, Fin.sum_univ_eight]; rfl
  simp only [f, full, map_add, map_smul, smul_eq_mul, X.one, t, b zero_lt_one (by omega), b zero_lt_two (by omega), b one_lt_two (by omega),
    ← add_assoc, add_comm _ T, Nat.reducePow]
  ring
theorem leaf {b j : ℕ} (hb : b < 2) (hj : j < 2 + 2 * w.toNat) : e (v.leaf w b j) =
    e (v.form w (Wires.fixedBy w b j)) + e (v.sign (index (5 - b))) * e (v.form w (Wires.fixedBy w b j + 2 ^ (5 - b))) := by
  rw [Wires.leaf, map_add, X.times 1 (by simp; omega)]
  cases w <;> simp only [Bool.toNat_true, Bool.toNat_false] at hj <;> interval_cases b <;> interval_cases j <;> rfl
theorem node {b x : ℕ} (hb : b < 2) (hx : x < 2) :
    e (v.node w b x) = if w then e (v.leaf w b (2 * x)) + e (v.sign (index 6)) * e (v.leaf w b (2 * x + 1)) else e (v.leaf w b x) := by
  cases w
  · rfl
  rw [Wires.node, if_pos rfl, if_pos rfl, map_add, X.times 2 (by simp; omega)]
  interval_cases b <;> interval_cases x <;> rfl
theorem side {b : ℕ} (hb : b < 2) : e (v.side w b) = e (v.node w b 0) + e (v.sign (index (4 + b))) * e (v.node w b 1) := by
  rw [Wires.side, map_add, X.times (2 + w.toNat) (by cases w <;> simp <;> omega)]
  cases w <;> interval_cases b <;> rfl
theorem tree : e (v.side w 0 + v.times (index 3) 0) = full (coef w) (fun i => e (v.sign (index i))) (6 + w.toNat) 0 := by
  have t : e (v.times (index 3) 0) = e (v.sign (index 3)) * e (v.side w 1) := X.times (3 + w.toNat) (by simp)
  cases w <;> simp (disch := simp) only [map_add, t, X.side, X.node, X.leaf, X.form, Wires.fixedBy, full, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
    Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, if_true, if_false] <;> ring
end Exact

/-- **True values.** On the signs of the bits `z` the output is the coin of these bits. -/
theorem valued {n : ℕ} {far : ℤ} {w : Bool} {v : Wires} {e : Form →ₗ[Fp] Fp} (z : Free n w) (hn : 3 ≤ n) (X : Exact n far w v e)
    (bits : ∀ i, e (v.sign (bit i.val)) = if z.1 i then 1 else -1) (idx : ∀ i, e (v.sign (index i.val)) = if z.2 i then 1 else -1) :
    toScore (e (v.E n far w)) = coinOf n far w z := by
  have K := X.chain hn (l := List.ofFn z.1) List.length_ofFn (fun i h => by simpa using bits ⟨i, by simpa using h⟩) (n - 2) (by omega)
  have J := X.tree.trans (full_table _ (6 + w.toNat) (fun J => ((if w then combIntegers else shortComb).getD J 0 : ℕ)) (∑ i, if z.2 i then 2 ^ i.val else 0)
    (indexOf_val _ ▸ (indexOf _ z.2).2) fun i hi => by rw [testBit_index w z.2 ⟨i, hi⟩]; exact idx ⟨i, hi⟩)
  have : (3 * 2 ^ 37 : Fp) ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ two_ne)
  rw [Wires.E, map_add, map_smul, K, J, Nat.sub_self, List.drop_zero, lead_eq, List.length_ofFn, smul_eq_mul]
  refine .trans (congrArg toScore ?_) (map_intCast toScore _)
  generalize (if w then combIntegers else shortComb).getD _ 0 = c
  split_ifs
  · push_cast; ring
  · rw [add_sub_cancel, mul_div_cancel₀ _ this]; push_cast; rfl

end Glaze.Game.Joined.OnEngine
