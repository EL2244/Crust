import Sylvanite.Proof.Math.Sampler.Basic
import Sylvanite.Spec.Lemmas.Eqns.Spec.Oracle
/-! Independent uniform coordinates, and the chance that a uniform word passes the grinding test. -/
open PMF ENNReal
namespace Sylvanite

/-- Independent uniform coordinates. -/
theorem Pr_forall {ι α} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] (P : α → Prop) :
    Pr (uniformOfFintype (ι → α)) (fun w => ∀ i, P (w i)) =
      Pr (uniformOfFintype α) P ^ Fintype.card ι := by
  classical
  simp only [Pr, toOuterMeasure_uniformOfFintype_apply]
  have : Fintype.card {w : ι → α | ∀ i, P (w i)} = Fintype.card {a | P a} ^ Fintype.card ι := by
    rw [← Fintype.card_fun]
    exact Fintype.card_congr (Equiv.subtypePiEquivPi (β := fun _ => α) (p := fun _ => P))
  rw [this, Fintype.card_fun]
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

namespace Sampler

/-- A uniform word passes the grinding test with chance `2 ^ -g`. -/
theorem Pr_grind {g} (hg : g ≤ 64) :
    Pr (uniformOfFintype Word) (fun w => low g w = 0) = ((2 : ℝ≥0∞) ^ g)⁻¹ := by
  have := map_low_apply hg 0
  rw [if_pos (by positivity), ← toOuterMeasure_apply_singleton, toOuterMeasure_map_apply] at this
  exact this

end Sampler
end Sylvanite
