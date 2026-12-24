import ExactSeeds.Proof.WidePlan
import LowerBounds.Exact.Proof.View
/-! # The chances of events on the finer view are means over coins -/
noncomputable section
namespace ExactSeeds.Proof.Wide
open Classical Finset Common
open LowerBounds.Exact (measure_map_unif measure_bind_unif)
open scoped BigOperators

theorem finerLaw_real (A : Mat) (D : Sets) : finerLaw D (realDraw A) =
    (unif Coins).bind fun z => (unif Gate).map fun m => finer D (value z, A.app (modq (value z))) m := by
  show PMF.bind (PMF.map _ (PMF.map _ (unif Coins))) _ = _
  rw [PMF.bind_map, PMF.bind_map]
  rfl
theorem finerLaw_middle (D : Sets) : finerLaw D middleDraw =
    (unif Coins).bind fun z => (unif (Vec 6 Fq)).bind fun w => (unif Gate).map fun m => finer D (value z, w) m := by
  show PMF.bind (PMF.bind (PMF.map _ (unif Coins)) fun y => PMF.bind (unif (Vec 6 Fq)) fun w => PMF.pure (y, w)) _ = _
  rw [PMF.bind_bind, PMF.bind_map]
  refine congrArg _ (funext fun z => ?_)
  rw [Function.comp_apply, PMF.bind_bind]
  refine congrArg _ (funext fun w => ?_)
  rw [PMF.pure_bind]
  rfl

attribute [local irreducible] finer
theorem laws : Laws := fun A D E => by
  rw [finerLaw_real, finerLaw_middle, measure_bind_unif, measure_bind_unif]
  refine ⟨expect_congr rfl fun z _ => measure_map_unif _ _, expect_congr rfl fun z _ => ?_⟩
  rw [measure_bind_unif]
  exact expect_congr rfl fun w _ => measure_map_unif _ _
end ExactSeeds.Proof.Wide
