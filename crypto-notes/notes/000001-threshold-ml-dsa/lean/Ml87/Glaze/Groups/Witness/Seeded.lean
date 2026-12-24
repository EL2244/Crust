import Ml87.Glaze.Groups.Proof.Key.Guess
import Ml87.Glaze.Groups.Proof.Session.Parts
/-! # A deal from 64 bytes misses the premise of `Guess` -/
namespace Glaze.Game.Joined.Groups.Witness
open Common Finset Real Classical
open scoped ENNReal

/-- A deal that is a fixed function of 512 uniform bits is not within `2⁻⁵⁰` of the exact deal at the order `2¹⁴`: one of its values has mass `2⁻⁵¹²` or more, and `t₁` of this value is a guess. -/
theorem seededMisses : ∀ ρ ∈ keys, ∀ f : (Fin 512 → Bool) → Deal ρ,
    ¬ renyi 16384 ((Common.unif (Fin 512 → Bool)).map f) (deal ρ) ≤ .ofReal (exp (16383 * 2 ^ (-50 : ℝ))) := by
  intro ρ row f near
  obtain ⟨S, -, c⟩ := exists_subset_card_eq (s := (univ : Finset (Party ρ))) (n := ρ.T - 1)
    (by simpa using (by decide +kernel : ∀ ρ ∈ keys, ρ.T - 1 ≤ ρ.N) ρ row)
  have h := ((guess.2 ρ row ⟨S, c⟩ fun A _ => high (Common.image A (f 0).secret)).2 _ near)
  have one (A : Mat) : (2⁻¹ : ℝ≥0∞) ^ 512 ≤ ((Common.unif (Fin 512 → Bool)).map f).toOuterMeasure {d | high (Common.image A d.secret) = high (Common.image A (f 0).secret)} := by
    rw [PMF.toOuterMeasure_map_apply]
    have a : (Common.unif (Fin 512 → Bool)).toOuterMeasure {0} = 2⁻¹ ^ 512 := by
      rw [PMF.toOuterMeasure_apply_singleton, Common.unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
    exact a.ge.trans (MeasureTheory.measure_mono fun x e => by cases e; rfl)
  have low : (2⁻¹ : ℝ≥0∞) ^ 512 ≤ 2⁻¹ ^ 567 := by
    have each (c : ℝ≥0∞) (g : Mat → ℝ≥0∞) (e : ∀ A, c ≤ g A) : c ≤ mean (Common.unif Mat) g :=
      calc c = ∑' A, Common.unif Mat A * c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ ≤ _ := ENNReal.tsum_le_tsum fun A => mul_le_mul_right (e A) _
    exact (each _ _ one).trans h
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ENNReal.inv_le_inv] at low
  exact absurd (by exact_mod_cast low : (2 : ℕ) ^ 567 ≤ 2 ^ 512) (not_le.2 (Nat.pow_lt_pow_right one_lt_two (by norm_num)))

end Glaze.Game.Joined.Groups.Witness
