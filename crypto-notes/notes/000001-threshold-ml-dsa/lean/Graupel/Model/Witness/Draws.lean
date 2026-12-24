import Graupel.Model.Statement
import Common.Laws
/-! # Checks on the draws: the key test, a lock secret and the sparse ternary draw -/
noncomputable section
namespace Graupel.Model
open Classical Finset Function Common
open scoped ENNReal

theorem zero_key_mem : ((0 : Vec 5 ℤ), (0 : Vec 6 ℤ)) ∈ Stock.key.support := by
  have h5 : (0 : Vec 5 ℤ) ∈ (boxInt 5 (-4) 8).support := by
    rw [boxInt, PMF.monad_map_eq_map, PMF.support_map]; exact ⟨fun _ => 4, by simp, funext fun _ => by simp⟩
  have h6 : (0 : Vec 6 ℤ) ∈ (boxInt 6 (-4) 8).support := by
    rw [boxInt, PMF.monad_map_eq_map, PMF.support_map]; exact ⟨fun _ => 4, by simp, funext fun _ => by simp⟩
  simp only [Stock.key]
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, h5, (PMF.mem_support_bind_iff _ _ _).2 ⟨_, h6, PMF.mem_support_pure_iff _ _ |>.2 rfl⟩⟩
theorem zero_key_test : KeyTest ((0 : Vec 5 ℤ), (0 : Vec 6 ℤ)) := by
  simp [KeyTest, correlation, polyMul, sideSum, part, polyConj]
theorem test_rate : TestRate := by
  have le1 : chance Stock.key KeyTest ≤ 1 := by
    rw [chance, PMF.toOuterMeasure_apply]
    exact (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans_eq (PMF.tsum_coe _)
  refine ⟨ENNReal.toReal_pos ?_ (ne_top_of_le_ne_top ENNReal.one_ne_top le1), ?_⟩
  · rw [chance, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
    exact ⟨_, zero_key_mem, zero_key_test⟩
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using le1)
/-- The secret with 1 on all 960 coefficients in use. -/
def allOnes : LockSecret := fun i => if i.val % 256 < 240 then 1 else 0
theorem ternary_one : ternary 1 = 4⁻¹ := by
  rw [ternary, PMF.map_apply, tsum_fintype]; simp [Fintype.sum_prod_type]
theorem secret_norm : SecretNorm := by
  refine ⟨allOnes, ?_, by decide +kernel⟩
  rw [PMF.mem_support_iff, lockSecret, each_apply, Finset.prod_ne_zero_iff]
  intro i _
  by_cases h : i.val % 256 < 240
  · simp [allOnes, h, ternary_one]
  · simp only [allOnes, h, if_false]
    change ¬ (PMF.pure (0 : ℤ)) 0 = 0
    simp
theorem thirty : (30 : ℝ≥0∞) * 32⁻¹ = 15 / 16 := by
  rw [ENNReal.div_eq_inv_mul, show (30 : ℝ≥0∞) = 15 * 2 by norm_num, show (32 : ℝ≥0∞) = 16 * 2 by norm_num,
    ENNReal.mul_inv (by simp) (by simp), mul_comm (16 : ℝ≥0∞)⁻¹, ← mul_assoc, mul_assoc 15, ENNReal.mul_inv_cancel (by simp) (by simp),
    mul_one, mul_comm]
theorem sparse : Sparse := by
  have e (z : ℤ) : sparseTernary z =
      (#{i : Fin 32 | z = (if i = 0 then 1 else if i = 1 then -1 else 0)} : ℝ≥0∞) * 32⁻¹ := by
    rw [sparseTernary, PMF.map_apply, tsum_fintype]
    simp only [unif, PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp
  refine ⟨?_, ?_, ?_⟩ <;> rw [e]
  · rw [show #{i : Fin 32 | (0 : ℤ) = (if i = 0 then 1 else if i = 1 then -1 else 0)} = 30 by decide]
    exact_mod_cast thirty
  · rw [show #{i : Fin 32 | (1 : ℤ) = (if i = 0 then 1 else if i = 1 then -1 else 0)} = 1 by decide]; simp
  · rw [show #{i : Fin 32 | (-1 : ℤ) = (if i = 0 then 1 else if i = 1 then -1 else 0)} = 1 by decide]; simp
end Graupel.Model
