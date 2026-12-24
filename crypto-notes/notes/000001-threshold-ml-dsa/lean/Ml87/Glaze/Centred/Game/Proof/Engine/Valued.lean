import Ml87.Glaze.Centred.Game.Proof.Engine.Masks
import Ml87.Glaze.Centred.Game.Proof.Engine.Drawn
-- A copy of `Glaze.Centred.Game.Proof.Engine.Valued` at the constants of ML-DSA-87.
/-! # The pool on the engine: the true values of an attempt -/
noncomputable section
namespace Glaze.Game.OnEngine
open Sign Fresh Finset
open Moulin (Fp)
attribute [local irreducible] combIntegers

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
/-- On the signs of an index the polynomial is the comb at this index. -/
theorem full_coef (J : ℕ) (hJ : J < 128) (hs : ∀ i < 7, s i = if J.testBit i then 1 else -1) :
    full coef s 7 0 = combIntegers.getD J 0 := by
  have inner (J' : ℕ) : ∑ S ∈ range 128, (∏ i ∈ range 7, if S.testBit i ∧ ¬ J'.testBit i then (-1 : Fp) else 1) *
      (∏ i ∈ range 7, if S.testBit i then s i else 1) = ∏ i ∈ range 7, (1 + if J'.testBit i then s i else -s i) := by
    rw [← full_one _ 7 0, full_eq]
    refine sum_congr rfl fun S _ => ?_
    rw [one_mul, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by cases S.testBit i <;> cases J'.testBit i <;> simp
  have own : ∏ i ∈ range 7, (1 + if J.testBit i then s i else -s i) = 128 := by
    rw [prod_congr rfl (g := fun _ => 2) fun i hi => by rw [hs i (mem_range.1 hi)]; cases J.testBit i <;> simp <;> norm_num]
    norm_num
  have other (J' : ℕ) (h' : J' ∈ range 128) (ne : J' ≠ J) : ∏ i ∈ range 7, (1 + if J'.testBit i then s i else -s i) = 0 := by
    obtain ⟨i, hi⟩ := not_forall.1 (mt Nat.eq_of_testBit_eq ne)
    have lt : i < 7 := by
      by_contra h
      have : 128 ≤ 2 ^ i := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 h)
      rw [Nat.testBit_lt_two_pow (hJ.trans_le this), Nat.testBit_lt_two_pow ((mem_range.1 h').trans_le this)] at hi
      exact hi rfl
    refine prod_eq_zero (mem_range.2 lt) ?_
    rw [hs i lt]
    revert hi
    cases J.testBit i <;> cases J'.testBit i <;> simp
  have h128 : (128 : Fp) ≠ 0 := by decide
  rw [full_eq]
  simp only [coef, add_zero, mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm, show 2 ^ 7 = 128 from rfl]
  simp only [← mul_sum, inner]
  rw [sum_eq_single_of_mem J (mem_range.2 hJ) fun J' h' ne => by rw [other J' h' ne, mul_zero], own]
  field_simp
end Comb
theorem testBit_indexOf : ∀ (z : Fin 7 → Bool) (i : Fin 7), (∑ i : Fin 7, if z i then 2 ^ i.val else 0).testBit i = z i := by
  decide +kernel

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

/-! ## One attempt on true values -/
/-- The evaluation keeps products, and each opened value is its value less its mask. -/
structure Exact (n : ℕ) (far : Fp) (w : Wires) (e : Form →ₗ[Fp] Fp) : Prop where
  one : e 1 = 1
  xx : ∀ y y', Paired n y y' → e (w.xx y y') = e (w.x y) * e (w.x y')
  t : ∀ s m, Masks n s m → w.t m = e (w.carried n far m - w.x m)
namespace Exact
variable {n : ℕ} {far : Fp} {w : Wires} {e : Form →ₗ[Fp] Fp} (X : Exact n far w e) {a a' : Sign} {j : ℕ}
include X
theorem both (h : Paired n (source a) (source a')) : e (w.both a a') = e (w.sign a) * e (w.sign a') := by
  simp only [Wires.both, Wires.sign, map_smul, smul_eq_mul, X.xx _ _ h]; ring
theorem times (s : ℕ) (h : Masks n s (twin a j)) : e (w.times a j) = e (w.sign a) * e (w.carried n far (twin a j)) := by
  simp only [Wires.times, Wires.sign, map_smul, map_add, map_sub, smul_eq_mul, X.xx _ _ h.paired, X.t _ _ h]; ring
theorem chain (hn : 3 ≤ n) {l : List Bool} (hl : l.length = n)
    (hb : ∀ i (h : i < l.length), e (w.sign (bit i)) = if l[i] then 1 else -1) :
    ∀ d, d + 2 ≤ n → e (w.chain n far d) = lead (far / (3 * 2 ^ 37) - n) (l.drop (n - 2 - d))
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
theorem form (T : ℕ) : e (w.form T) = full coef (fun i => e (w.sign (index i))) 3 T := by
  have b {i j} (h : i < j) (hj : j < 3) := X.both (paired_base h hj)
  have t : e (w.times (index 2) 0) = e (w.sign (index 2)) * e (w.both (index 0) (index 1)) := X.times 0 (by simp)
  have f : e (w.form T) = e (coef T • 1 + coef (T + 1) • w.sign (index 0) + coef (T + 2) • w.sign (index 1) +
      coef (T + 3) • w.both (index 0) (index 1) + coef (T + 4) • w.sign (index 2) + coef (T + 5) • w.both (index 0) (index 2) +
      coef (T + 6) • w.both (index 1) (index 2) + coef (T + 7) • w.times (index 2) 0) := by
    rw [Wires.form, Fin.sum_univ_eight]; rfl
  simp only [f, full, map_add, map_smul, smul_eq_mul, X.one, t, b zero_lt_one (by omega), b zero_lt_two (by omega), b one_lt_two (by omega),
    ← add_assoc, add_comm _ T, Nat.reducePow]
  ring
theorem leaf {b x z : ℕ} (hb : b < 2) (hx : x < 2) (hz : z < 2) : e (w.leaf b x z) =
    e (w.form (Wires.fixedBy b x z)) + e (w.sign (index (5 - b))) * e (w.form (Wires.fixedBy b x z + 2 ^ (5 - b))) := by
  rw [Wires.leaf, map_add, X.times 1 (by simp; omega)]
  interval_cases b <;> interval_cases x <;> interval_cases z <;> rfl
theorem node {b x : ℕ} (hb : b < 2) (hx : x < 2) : e (w.node b x) = e (w.leaf b x 0) + e (w.sign (index 6)) * e (w.leaf b x 1) := by
  rw [Wires.node, map_add, X.times 2 (by simp; omega)]
  interval_cases b <;> interval_cases x <;> rfl
theorem side {b : ℕ} (hb : b < 2) : e (w.side b) = e (w.node b 0) + e (w.sign (index (4 + b))) * e (w.node b 1) := by
  rw [Wires.side, map_add, X.times 3 (by simp; omega)]
  interval_cases b <;> rfl
theorem tree : e (w.side 0 + w.times (index 3) 0) = full coef (fun i => e (w.sign (index i))) 7 0 := by
  have t : e (w.times (index 3) 0) = e (w.sign (index 3)) * e (w.side 1) := X.times 4 (by simp)
  simp (disch := omega) only [map_add, t, X.side, X.node, X.leaf, X.form, Wires.fixedBy, full, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
    Nat.reducePow, Nat.reduceEqDiff, if_true, if_false]
  ring
theorem mac {v l : ℕ} (hv : v < 5) (hl : l < 3) : e (w.mac v l) = e (w.x (mask v)) * e (w.x (key false l)) := by
  have t : w.t (key true l) = e (w.x (key false l) - w.x (key true l)) := X.t 0 _ (by simpa)
  rw [Wires.mac, map_add, map_smul, X.xx _ _ (paired_key hv hl), t, map_sub, smul_eq_mul]
  by_cases h : 3 ≤ v <;> simp only [h, decide_true, decide_false, if_true, if_false] <;> ring
theorem tag {l : ℕ} (hl : l < 3) : e (w.output n far (8 + l)) = e (w.E n far) * e (w.x (key false l)) := by
  have t : w.t (mask 0) = e (w.E n far - w.x (mask 0)) := X.t (max (n - 2) 5) _ (by simp)
  have o : w.output n far (8 + l) = w.mac 0 l + w.t (mask 0) • w.x (key false l) := by interval_cases l <;> rfl
  rw [o, map_add, map_smul, X.mac (by omega) hl, t, map_sub, smul_eq_mul]; ring
theorem tags {j l : ℕ} (hj : j < 4) (hl : l < 3) :
    e (w.output n far (11 + 3 * j + l)) = e (w.x (mask (1 + j))) * e (w.x (key false l)) := by
  have o : w.output n far (11 + 3 * j + l) = w.mac (1 + j) l + (0 : Fp) • w.x (key false l) := by
    interval_cases j <;> interval_cases l <;> rfl
  rw [o, zero_smul, add_zero, X.mac (by omega) hl]
end Exact

theorem valued : Valued := by
  intro ρ w e z n hn one xx t bits idx μ Δ
  have X : Exact n ρ.far w e := ⟨one, xx, t⟩
  have K := X.chain hn (l := List.ofFn z.1.1) List.length_ofFn (fun i h => by simpa using bits ⟨i, by simpa using h⟩) (n - 2) (by omega)
  have J := X.tree.trans (full_coef _ (∑ i : Fin 7, if z.1.2 i then 2 ^ i.val else 0) (indexOf_val _ ▸ (indexOf z.1.2).2) fun i hi => by
    rw [testBit_indexOf z.1.2 ⟨i, hi⟩]; exact idx ⟨i, hi⟩)
  have E : toScore (e (w.E n ρ.far)) = (coinOf ρ z).1 := by
    have : (3 * 2 ^ 37 : Fp) ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ two_ne)
    rw [Wires.E, map_add, map_smul, K, J, Nat.sub_self, List.drop_zero, lead_eq, List.length_ofFn, smul_eq_mul]
    refine .trans (congrArg toScore ?_) (map_intCast toScore _)
    split_ifs
    · push_cast; ring
    · rw [add_sub_cancel, mul_div_cancel₀ _ this]; push_cast; rfl
  have get (v : ℕ) (h : v < 23) : ((ZMod.val (((List.range 23).map fun v => e (w.output n ρ.far v)).getD (23 * 0 + v) 0) : ℕ) : Score) =
      toScore (e (w.output n ρ.far v)) := by
    rw [val_eq_toScore]; simp [List.getD_eq_getElem?_getD, h]
  refine Prod.ext ((get 0 (by omega)).trans E) (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun l => ?_)
    (Prod.ext (funext fun l => ?_) (funext₂ fun j l => ?_))))
  · refine (get (1 + j) (by omega)).trans (.trans ?_ (val_eq_toScore _).symm)
    rw [← μ]; fin_cases j <;> rfl
  · refine (get (5 + l) (by omega)).trans (.trans ?_ (val_eq_toScore _).symm)
    rw [← Δ]; fin_cases l <;> rfl
  · refine (get (8 + l) (by omega)).trans ?_
    rw [X.tag l.2, map_mul, E, Δ, ← val_eq_toScore]; rfl
  · refine (get (11 + 3 * j + l) (by omega)).trans ?_
    rw [X.tags j.2 l.2, map_mul, μ, Δ, ← val_eq_toScore, ← val_eq_toScore]; rfl

end Glaze.Game.OnEngine
