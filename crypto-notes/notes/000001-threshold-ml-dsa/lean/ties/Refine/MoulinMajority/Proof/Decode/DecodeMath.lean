import Refine.MoulinMajority.Proof.Decode.SolveMath
import MoulinMajority.Proof.AlgJudgeDecode
open MoulinMajority
/-! # Why the decoder's system finds the polynomial -/
noncomputable section
namespace Refine.Moulin.Plan
open Rust
open Classical Finset Polynomial
variable {K : Type} [_root_.Field K]

def pol (n : ℕ) (g : ℕ → K) : K[X] := ∑ k ∈ range n, C (g k) * X ^ k
theorem pol_coeff (n : ℕ) (g : ℕ → K) (k : ℕ) : (pol n g).coeff k = if k < n then g k else 0 := by
  simp [pol, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
theorem pol_natDegree (f : ℕ) (g : ℕ → K) : (pol (f + 1) g).natDegree ≤ f :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by rw [pol_coeff, if_neg (by omega)]
theorem pol_eval (n : ℕ) (g : ℕ → K) (x : K) : (pol n g).eval x = ∑ k ∈ range n, g k * x ^ k := by simp [pol, eval_finsetSum]
theorem pol_monic {d : ℕ} {p : ℕ → K} (h : p d = 1) : (pol (d + 1) p).Monic ∧ (pol (d + 1) p).natDegree = d := by
  have h1 : (pol (d + 1) p).coeff d = 1 := by rw [pol_coeff, if_pos (by omega), h]
  have h2 : (pol (d + 1) p).natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero (pol_natDegree d p) (by rw [h1]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, h2, h1], h2⟩
theorem pol_coeffs (a : K[X]) {n : ℕ} (h : a.natDegree < n) : pol n a.coeff = a := Judge.sum_coeff a h

theorem divide_step {n l d i : ℕ} {c r p : ℕ → K} {w : K} (hi : i < l) (hd : i + (d + 1) ≤ n) (hc : c i = 0) :
    pol l (fun k => if k = i then w else c k) * pol (d + 1) p +
      pol n (fun k => if i ≤ k ∧ k < i + (d + 1) then r k - w * p (k - i) else r k) = pol l c * pol (d + 1) p + pol n r := by
  have h1 : pol l (fun k => if k = i then w else c k) = pol l c + C w * X ^ i := by
    ext k
    rw [coeff_add, pol_coeff, pol_coeff, coeff_C_mul_X_pow]
    split_ifs <;> first | omega | simp_all
  have h2 : pol n (fun k => if i ≤ k ∧ k < i + (d + 1) then r k - w * p (k - i) else r k) =
      pol n r - C w * (pol (d + 1) p * X ^ i) := by
    ext k
    rw [coeff_sub, coeff_C_mul, coeff_mul_X_pow', pol_coeff, pol_coeff, pol_coeff]
    split_ifs <;> first | omega | simp
  rw [h1, h2]; ring
theorem pol_eq_zero {n : ℕ} {r : ℕ → K} (h : ∀ k < n, r k = 0) : pol n r = 0 := by
  ext k; rw [pol_coeff]; split_ifs with c <;> simp [h, c]
theorem rest_zero {n d : ℕ} {r p : ℕ → K} (hp : p d = 1) (hd : d ≤ n) (hr : ∀ k, d ≤ k → k < n → r k = 0)
    (h : pol (d + 1) p ∣ pol n r) : ∀ k < d, r k = 0 := fun k hk => by
  have h0 : pol n r = 0 := by
    refine eq_zero_of_dvd_of_degree_lt h ?_
    rw [degree_eq_natDegree (pol_monic hp).1.ne_zero, (pol_monic hp).2, degree_lt_iff_coeff_zero]
    intro j hj
    rw [pol_coeff]; split_ifs with c
    · exact hr j hj c
    · rfl
  have := pol_coeff n r k
  rwa [h0, coeff_zero, if_pos (by omega), eq_comm] at this

def bw (e q : ℕ) (x y : K) (k : ℕ) : K := if k < e then -(y * x ^ k) else if k < e + q then x ^ (k - e) else y * x ^ e
def locator (e : ℕ) (z : ℕ → K) : K[X] := pol (e + 1) fun k => if k < e then z k else 1
theorem locator_monic (e : ℕ) (z : ℕ → K) : (locator e z).Monic ∧ (locator e z).natDegree = e := pol_monic (by simp)
theorem bw_solves (e q : ℕ) (x y : K) (z : ℕ → K) : ∑ c ∈ range (e + q), bw e q x y c * z c = bw e q x y (e + q) ↔
    (pol q fun k => z (e + k)).eval x = y * (locator e z).eval x := by
  rw [sum_range_add, locator, pol_eval, pol_eval, sum_range_succ, if_neg (lt_irrefl e), bw, if_neg (by omega), if_neg (by omega)]
  have h1 : ∑ c ∈ range e, bw e q x y c * z c = -y * ∑ k ∈ range e, (if k < e then z k else 1) * x ^ k := by
    rw [mul_sum]; exact sum_congr rfl fun k hk => by rw [bw, if_pos (mem_range.1 hk), if_pos (mem_range.1 hk)]; ring
  have h2 : ∑ c ∈ range q, bw e q x y (e + c) * z (e + c) = ∑ k ∈ range q, z (e + k) * x ^ k :=
    sum_congr rfl fun k hk => by
      rw [bw, if_neg (by omega), if_pos (by have := mem_range.1 hk; omega), Nat.add_sub_cancel_left, mul_comm]
  rw [h1, h2]
  constructor <;> intro h <;> linear_combination h
variable {n f e : ℕ} {x y : ℕ → K} {a : K[X]}
theorem bw_exists (ha : a.natDegree ≤ f) (hm : #{i ∈ range n | a.eval (x i) ≠ y i} ≤ e) :
    ∃ z, SolvesAll (e + (e + f + 1)) n (fun i => bw e (e + f + 1) (x i) (y i)) z := by
  set Err := {i ∈ range n | a.eval (x i) ≠ y i}
  have hpm : (∏ i ∈ Err, (X - C (x i))).Monic := monic_prod_of_monic _ _ fun p _ => monic_X_sub_C _
  set E : K[X] := (∏ i ∈ Err, (X - C (x i))) * X ^ (e - #Err)
  have hEm : E.Monic := hpm.mul (monic_X_pow _)
  have hEd : E.natDegree = e := by
    rw [hpm.natDegree_mul (monic_X_pow _), natDegree_prod_of_monic _ _ fun p _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, natDegree_X_pow]; omega
  refine ⟨fun k => if k < e then E.coeff k else (a * E).coeff (k - e), fun i hi => (bw_solves _ _ _ _ _).2 ?_⟩
  have h1 : (pol (e + f + 1) fun k => if e + k < e then E.coeff (e + k) else (a * E).coeff (e + k - e)) = a * E := by
    rw [← pol_coeffs (a * E) (n := e + f + 1) (natDegree_mul_le.trans_lt (by omega))]
    congr 1; funext k; rw [if_neg (by omega), Nat.add_sub_cancel_left, pol_coeffs (a * E) (natDegree_mul_le.trans_lt (by omega))]
  have h2 : locator e (fun k => if k < e then E.coeff k else (a * E).coeff (k - e)) = E := by
    ext k
    rw [locator, pol_coeff]
    split_ifs with c1 c2
    · rfl
    · rw [show k = E.natDegree by omega, hEm.coeff_natDegree]
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  rw [h1, h2, eval_mul]
  by_cases c : a.eval (x i) = y i
  · rw [c]
  · have : E.eval (x i) = 0 := by
      rw [eval_mul, eval_prod, prod_eq_zero (mem_filter.2 ⟨mem_range.2 hi, c⟩) (by simp), zero_mul]
    rw [this, mul_zero, mul_zero]
theorem bw_quotient (hx : Set.InjOn x (range n)) (hn : f + 1 + 2 * e ≤ n) (ha : a.natDegree ≤ f)
    (hm : #{i ∈ range n | a.eval (x i) ≠ y i} ≤ e) {z : ℕ → K}
    (hz : SolvesAll (e + (e + f + 1)) n (fun i => bw e (e + f + 1) (x i) (y i)) z) :
    pol (e + f + 1) (fun k => z (e + k)) = a * locator e z := by
  have hs := card_filter_add_card_filter_not (s := range n) fun i => a.eval (x i) = y i
  rw [card_range] at hs
  refine Judge.eq_of_agree (T := {i ∈ range n | a.eval (x i) = y i}) (hx.mono (coe_subset.2 (filter_subset _ _)))
    (pol_natDegree _ _) (natDegree_mul_le.trans (by rw [(locator_monic e z).2]; omega)) (by simp only [ne_eq] at hm; omega) fun i hi => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hi
  rw [(bw_solves _ _ _ _ _).1 (hz i (mem_range.1 h1)), eval_mul, h2]
end Refine.Moulin.Plan
