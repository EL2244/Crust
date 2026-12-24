import Graupel.Turns.Count.Proof.Rows
/-! From the count to the chance that a uniform token passes. -/
namespace Graupel.Turns
open Finset Common
open scoped ENNReal

/-- The chance that a uniform vector tk passes the test on x - tk is the share of passing vectors. -/
theorem chance_eq (T n b : ℕ) (x : Fin n → ZMod 128) :
    (unif (Fin n → ZMod 128)).toOuterMeasure {tk | score T (x - tk) ≤ b} = passing T n b / 128 ^ n := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  have : Fintype.card {tk : Fin n → ZMod 128 | score T (x - tk) ≤ b} = passing T n b := by
    rw [passing, ← Fintype.card_subtype]
    exact Fintype.card_congr ((Equiv.subLeft x).subtypeEquiv fun _ => Iff.rfl)
  rw [this]
  simp

theorem share_le {c N k : ℕ} (hN : 0 < N) (h : c * 2 ^ k ≤ N) : (c : ℝ≥0∞) / N ≤ 1 / 2 ^ k := by
  rw [ENNReal.div_le_iff (by exact_mod_cast hN.ne') (by simp), one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast h

theorem lt_share {c N k : ℕ} (hN : 0 < N) (h : N < c * 2 ^ k) : 1 / 2 ^ k < (c : ℝ≥0∞) / N := by
  rw [ENNReal.lt_div_iff_mul_lt (by simp) (Or.inl (by simp)), one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_lt_iff (by simp) (by simp)]
  exact_mod_cast h

theorem guess_holds : Guess := fun T h2 h128 =>
  ⟨count_le h2 h128, fun x => by
    rw [chance_eq]
    simpa using share_le (N := 128 ^ places T) (by positivity) (count_le h2 h128)⟩

theorem guarded_holds : Guarded := fun T x => by
  by_cases h : 2 ≤ T ∧ T ≤ 128
  · exact (MeasureTheory.measure_mono fun _ a => a.2.2).trans ((guess_holds T h.1 h.2).2 x)
  · rw [show {tk | Accepted T x tk} = ∅ from Set.eq_empty_of_forall_notMem fun _ a => h ⟨a.1, a.2.1⟩]
    simp

theorem length_holds : Length := fun T h2 h128 => by
  simpa using of_all (p := fun T => decide (lockLength T ≤ 10380) && decide (lockLength T ≤ lockPlaces T))
    (by decide +kernel) h2 h128

theorem empty_holds : EmptyPlaces := fun T h2 h128 => by
  have := empty_lt h2 h128
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ?_)) this, fun h => by
    rwa [if_pos h] at this⟩
  split_ifs <;> norm_num

theorem values_hold : CheckValues := by unfold CheckValues; decide +kernel
end Graupel.Turns
