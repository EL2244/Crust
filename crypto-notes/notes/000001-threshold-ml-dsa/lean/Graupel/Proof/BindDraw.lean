import Graupel.Proof.BindCount
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset Graupel.Reshare.Range
open Common (unif each mean ind)
open scoped ENNReal

theorem slot_chance (i : Fin 6) (φ : Slot i) (t : ZMod (primes i)) : chance half (φ · = t) = (primes i : ℝ≥0∞)⁻¹ := by
  rw [half_eq, show chance (unif RQ) (φ · = t) = chance (unif (ZMod (primes i))) (· = t) from
    chance_onto φ.toAddMonoidHom (ZMod.ringHom_surjective φ) (· = t), chance]
  exact (PMF.toOuterMeasure_apply_singleton _ _).trans (by rw [PMF.uniformOfFintype_apply, ZMod.card])
theorem sum_inv_le (k a b : ℕ) (hb : b ≠ 0) (h : (∑ i, ((primes i : ℚ) ^ k)⁻¹) ≤ a / b) :
    ∑ i, (primes i : ℝ≥0∞)⁻¹ ^ k ≤ a / b := by
  have e : ∀ i, (primes i : ℝ≥0∞)⁻¹ ^ k = ENNReal.ofReal (((primes i : ℝ) ^ k)⁻¹) := fun i => by
    have : (0 : ℝ) < primes i := by exact_mod_cast (primes_prime i).pos
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow this.le, ENNReal.ofReal_natCast, ENNReal.inv_pow]
  simp only [e]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_natCast b,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by simpa using (Rat.cast_le (K := ℝ)).2 h)

end Graupel.Proof.Bind
