import Graupel.Proof.Delivery.IdealAccept
/-! # Graupel: the chance of a heavy hint under the draw of the second part -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common Graupel.Live
open scoped ENNReal

theorem heavyLaw_eq (S : Finset Party) (k : Fin 7) : heavyLaw S k = (unif Residues).bind fun φ => testedKey.bind fun s =>
    (unif Mat).bind fun A => challengeDraw.bind fun pick => (unif (Party → Use.Coins .wideNoise)).bind fun u =>
      (unif (Party → Use.Coins .narrowNoise)).bind fun u' => (unif (Party → Vec 6 Fq)).bind fun P =>
        PMF.pure (∃ jc ∈ pick, 55 < weight (responseClear S A s (sharesClear S (nonce (plainBlock φ) k) u u') P jc.1 jc.2).h) :=
  rfl
/-- The chance of an event is the mass of True in the law of its truth. -/
theorem chance_eq_map {α : Type} (p : PMF α) (E : α → Prop) : chance p E = (p.map E True).toReal := by
  unfold chance
  congr 1
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext x
  simp
theorem heavy_part : Heavy := fun S k => by
  rw [chance_eq_map, heavy, heavyLaw_eq, drawLaw_eq]
  simp only [PMF.map_bind, PMF.pure_map, Draw.response, PMF.bind_const]
end Graupel.Luck.Ideal
