import Processor.JoinOpen
import Lang.CostErase
import Lang.CostBudget
import Orc.Under
/-! The chance that a program, run through a step function, wins, as a probability under the lazy oracle. -/
namespace MlDsa.Processor
open Skel
open Skel.Prog Skel.Dist Lang
open Problems (Y upd)

open Classical in
theorem wins_eq {C R W F : Type} (step : W → C → Orc (R × W)) (w : W) (won : F → W → Orc Bool) (A : Prog C R F) :
    wins step w won A = (((A.via step w).bind fun r => won r.1 r.2).run
      (@lazy _ _ (fun a b => propDecidable (a = b)) (FinSum.univ Y)) []).Pr (·.1) := by
  have : (inferInstance : DecidableEq XQ) = fun a b => propDecidable (a = b) := funext fun _ => funext fun _ => Subsingleton.elim ..
  rw [← this]; rfl
end MlDsa.Processor
