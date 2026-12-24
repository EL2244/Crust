import Moulin.Proof.Renyi.HermL5Closed
open Moulin.Proof.Renyi

open Finset Matrix

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def F1 (dv : ι → ℕ → ℝ) (U : Matrix ι ι ℝ) (K : ℕ) : (ι → ℝ) → ℝ :=
  Pi (rot U fun x => ∑ i, dv i K * h K (x i))

noncomputable def colFlip (U : Matrix ι ι ℝ) (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun ε a := if 0 ≤ U a i then ε a else !ε a
  invFun ε a := if 0 ≤ U a i then ε a else !ε a
  left_inv ε := by funext a; by_cases h : 0 ≤ U a i <;> simp [h]
  right_inv ε := by funext a; by_cases h : 0 ≤ U a i <;> simp [h]

lemma col_sgn {U : Matrix ι ι ℝ} (hU : Flat U) (i a : ι) (ε : ι → Bool) :
    U a i * sgn ε a = sgn (colFlip U i ε) a * (√(Fintype.card ι : ℝ))⁻¹ := by
  have hsq := hU.flat a i
  have habs : |U a i| = (√(Fintype.card ι : ℝ))⁻¹ := by
    rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_div' 1 (Nat.cast_nonneg _), Real.sqrt_one, one_div]
  have hc : colFlip U i ε a = if 0 ≤ U a i then ε a else !ε a := rfl
  unfold sgn
  rw [hc]
  by_cases h : 0 ≤ U a i
  · rw [if_pos h, show U a i = (√(Fintype.card ι : ℝ))⁻¹ from (abs_of_nonneg h) ▸ habs]
    split <;> ring
  · have e : U a i = -(√(Fintype.card ι : ℝ))⁻¹ := by
      rw [abs_of_neg (not_le.1 h)] at habs; linarith
    rw [if_neg h, e]
    cases ε a <;> simp

lemma avg_col {U} (hU : Flat U) (K : ℕ) (y : ι → ℝ) (i : ι) :
    avg (fun ε => h K ((Uᵀ *ᵥ Moulin.Proof.Renyi.flip ε y) i)) =
      avg (fun ε => h K (∑ a, sgn ε a * (√(Fintype.card ι : ℝ))⁻¹ * y a)) := by
  have key : ∀ ε, h K ((Uᵀ *ᵥ Moulin.Proof.Renyi.flip ε y) i) =
      h K (∑ a, sgn (colFlip U i ε) a * (√(Fintype.card ι : ℝ))⁻¹ * y a) := fun ε => by
    congr 1
    simp only [mulVec, dotProduct, transpose_apply, Moulin.Proof.Renyi.flip]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, col_sgn hU i a ε]
  unfold avg
  simp only [key]
  rw [(colFlip U i).sum_comp (fun ε => h K (∑ a, sgn ε a * (√(Fintype.card ι : ℝ))⁻¹ * y a))]

theorem F1_eq {U : Matrix ι ι ℝ} (hU : Flat U) (dv : ι → ℕ → ℝ) (K : ℕ) :
    F1 dv U K = FrK (fun k => (∑ i, dv i k) / Fintype.card ι) U 1 K := by
  funext y
  rw [herm_closed]
  set Φ := avg (fun ε => h K (∑ a, sgn ε a * (√(Fintype.card ι : ℝ))⁻¹ * y a))
  have lhs : F1 dv U K y = (∑ i, dv i K) * Φ := by
    unfold F1 Pi rot
    have : avg (fun ε => ∑ i, dv i K * h K ((Uᵀ *ᵥ Moulin.Proof.Renyi.flip ε y) i)) =
        ∑ i, dv i K * avg (fun ε => h K ((Uᵀ *ᵥ Moulin.Proof.Renyi.flip ε y) i)) := by
      unfold avg
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_div_assoc]
    rw [this, sum_mul]
    exact sum_congr rfl fun i _ => by rw [avg_col hU K y i]
  have rhs : ∑ i, avg (fun ε => h K ((Uᵀ *ᵥ Moulin.Proof.Renyi.flip ε y) i)) = (Fintype.card ι : ℝ) * Φ := by
    simp only [avg_col hU K y, sum_const, card_univ, nsmul_eq_mul, Φ]
  rw [lhs, rhs]
  by_cases hc : (Fintype.card ι : ℝ) = 0
  · have : (∑ i, dv i K) = 0 := by
      have : Fintype.card ι = 0 := by exact_mod_cast hc
      rw [Fintype.card_eq_zero_iff] at this
      simp
    simp [this, hc]
  · field_simp

end MoulinTracked.Proof.Signs
