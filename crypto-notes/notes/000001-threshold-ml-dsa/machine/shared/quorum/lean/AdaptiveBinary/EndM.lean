import AdaptiveBinary.ManyJoin
import AdaptiveBinary.End
import Adaptive.ManyTop
/-! The end theorems of the strong form on machine code. -/
namespace Threshold.Moulin.Adaptive
open Lang Processor On
noncomputable def reductionOnM := liftA (answer (shows JCode.entry)) id (reduceM (fun e => On.opened (JCode.entry e)) fits)
noncomputable def reductionOnB := liftA (answer (shows JCode.entry)) id (reduceB (fun e => On.opened (JCode.entry e)) fits)
noncomputable def reductionOnC := liftA (answer (shows JCode.entry)) id (reduceC (fun e => On.opened (JCode.entry e)) fits)
theorem strongOn : StrongOnA (moulin JCode.entry) JCode.entry reductionOnM :=
  blindOn.elim fun _ h => strongA_on (fun i => (carried i).1) tidy (strong_of h.1 h.2)
theorem boundOn : BoundOnA (moulin JCode.entry) JCode.entry reductionOnB :=
  blindOn.elim fun _ h => boundA_on (fun i => (carried i).1) tidy (bound_of h.1 h.2)
theorem singleOn : SingleOnA (moulin JCode.entry) JCode.entry reductionOnC :=
  blindOn.elim fun _ h => singleA_on (fun i => (carried i).1) tidy (single_of h.1 h.2)
end Threshold.Moulin.Adaptive
