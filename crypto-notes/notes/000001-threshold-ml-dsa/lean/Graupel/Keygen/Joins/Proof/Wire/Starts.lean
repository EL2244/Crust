import Graupel.Keygen.Joins.Proof.Wire.Plan
import Graupel.Keygen.Links.Proof.Starts
/-! # The values that are drawn before the run have the laws of the game on ideal channels -/
set_option synthInstance.maxSize 1024
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Common.Channels (win)
theorem starts : Starts := fun Λ T N C loads α F A => by
  have same : (Whole.Joins.host T N C loads F).ν = dist := funext fun z => by cases z <;> rfl
  let run (f x K sealed) : Whole.Code Prop := do
    let r ← (Prod.fst <$> (A ()).serve (simulated T N C F) (false, Seat.blank,
      ⟨default, 0, fun _ => none, fun _ => none, fun _ => none, fun _ => none, sealed, fun _ _ => none⟩)).serve ((Whole.Joins.host T N C loads F).ideal N C)
      (false, ⟨f, x, K, 0, fun _ => 21, fun _ _ => none, 0, 0, 0, none⟩, fun _ => none, none, F.init)
    (Whole.Joins.host T N C loads F).last r.1 r.2.2
  rw [Tapes.unif_eq]
  refine (Tapes.mean_early fun f x K sealed => win (ro dist) (run f x K sealed) fun _ => none).trans ?_
  rw [Whole.Joins.forge, Host.chance, Env.ofReal_pr, Env.law_true, same]
  refine Eq.symm ((mean_pure ..).trans ?_)
  refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  iterate 3 refine (mean_bind ..).trans (congrArg₂ _ (Tapes.unif_eq _) (funext fun _ => ?_))
  rfl
end Graupel.Keygen.Links.Joins
