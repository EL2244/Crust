import Graupel.Proof.Delivery.IdealSpec
import Graupel.Proof.TwoRowsLimbs
/-! # Graupel: the rejection test accepts on uniform residues, with a drawn challenge -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common Graupel.Live
open scoped ENNReal

/-- The test accepts at position k, for the challenge c, on the block of the residues φ. -/
def accepts (s : Pair) (Γ : Gamma) (k : Fin 7) (c : Challenge) (φ : Residues) : Bool :=
  let r := rejectionTest (plainBlock φ) k c s Γ; r.2 (rangeOf r.1)
theorem map_true_add_false {α : Type} (p : PMF α) (f : α → Bool) : p.map f true + p.map f false = 1 := by
  have h := (p.map f).tsum_coe
  rwa [tsum_bool, add_comm] at h
/-- The challenge that challengeDraw returns is good. -/
theorem good_of_draw {p : Option (Fin 16 × Challenge)} (h : p ∈ challengeDraw.support) {jc : Fin 16 × Challenge}
    (hc : jc ∈ p) : GoodChallenge jc.2 := by
  unfold challengeDraw at h
  rw [PMF.support_map] at h
  obtain ⟨cs, -, rfl⟩ := h
  obtain ⟨j, hj, rfl⟩ := Option.mem_map.1 hc
  have := List.find?_some hj
  simpa [firstGood, firstGood] using this
/-- A bound at each point of the support holds for the bind. -/
theorem le_bind {α β : Type} (p : PMF α) (f : α → PMF β) (S : Set β) (c : ℝ≥0∞)
    (h : ∀ a ∈ p.support, c ≤ (f a).toOuterMeasure S) : c ≤ (p.bind f).toOuterMeasure S := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc c = ∑' a, p a * c := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun a => by
      by_cases ha : a ∈ p.support
      · gcongr; exact h a ha
      · rw [(PMF.apply_eq_zero_iff _ _).2 ha, zero_mul, zero_mul]
/-- The parts of the draw that the test reads, with the residues drawn last. -/
theorem drawLaw_eq : drawLaw = (unif Residues).bind fun φ => testedKey.bind fun s =>
    (roundedGamma (gammaCentre s)).bind fun Γ => (unif Mat).bind fun A => challengeDraw.bind fun pick =>
      (unif (Party → Use.Coins .wideNoise)).bind fun u => (unif (Party → Use.Coins .narrowNoise)).bind fun u' =>
        (unif (Party → Vec 6 Fq)).bind fun P => PMF.pure ⟨φ, s, Γ, A, pick, u, u', P⟩ := rfl
end Graupel.Luck.Ideal
