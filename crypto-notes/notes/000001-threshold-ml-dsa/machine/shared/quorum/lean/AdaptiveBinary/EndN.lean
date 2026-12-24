import AdaptiveBinary.End
import AdaptiveBinary.JoinSide
import Adaptive.EndN
/-! The end theorem on disputes under adaptive corruption, on machine code. -/
namespace Threshold.Moulin.Adaptive
open Lang Processor On
noncomputable def reductionOnN := liftA (F := Plea × Bool × Caller Entry) (answer (shows JCode.entry)) (·.1) (reduceN (fun e => On.opened (JCode.entry e)) fits)
/-- **Disputes under adaptive corruption, on the binaries.** -/
theorem heardOn : HeardOnA (moulin JCode.entry) JCode.entry reductionOnN :=
  blindOn.elim fun _ h => heardA_on (fun i => (carried i).1) tidy (heard_of h.1 h.2 (E2E.AG.hopsU K) (E2E.AC.hopHeardA K))
end Threshold.Moulin.Adaptive
