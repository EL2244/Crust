import AdaptiveBinary.JoinSide
import AdaptiveBinary.End
import Adaptive.EndS
import Adaptive.EndA
/-! The other end theorems under adaptive corruption on machine code. -/
namespace Threshold.Moulin.Adaptive
open Lang Processor On
noncomputable def reductionOnS := liftA (answer (shows JCode.entry)) id (reduceS (fun e => On.opened (JCode.entry e)) fits)
noncomputable def reductionOnH :=
  liftA (answer (shows JCode.entry)) id (reduceH (fun e => On.opened (JCode.entry e)) fits (E2E.AS.simS K) E2E.AS.simG)
noncomputable def reductionOnA :=
  liftA (answer (shows JCode.entry)) (List.map fun x : LastOn Bool => x.1) (reduceA (fun e => On.opened (JCode.entry e)) fits)
noncomputable def reductionOnL :=
  liftA (answer (shows JCode.entry)) (List.map fun x : TryOn Bool => x.1) (reduceL (fun e => On.opened (JCode.entry e)) fits)
noncomputable def reductionOnP :=
  liftA (answer (shows JCode.entry)) (List.map fun x : TryOn Bool => x.1) (reduceP (fun e => On.opened (JCode.entry e)) fits)
theorem sureOn : SureOnA (moulin JCode.entry) JCode.entry reductionOnS :=
  blindOn.elim fun _ h => sureA_on (fun i => (carried i).1) tidy (sure_of h.1 h.2)
theorem hiddenOn : HiddenOnA (moulin JCode.entry) JCode.entry reductionOnH :=
  blindOn.elim fun _ h => hiddenA_on (fun i => (carried i).1) tidy (hidden_of h.1 h.2)
theorem alignedOn : AlignedOnA (moulin JCode.entry) JCode.entry reductionOnA :=
  blindOn.elim fun _ h => alignedA_on (fun i => (carried i).1) tidy (aligned_of h.1 h.2)
theorem lockedOn : LockedOnA (moulin JCode.entry) JCode.entry reductionOnL :=
  blindOn.elim fun _ h => lockedA_on (fun i => (carried i).1) tidy (locked_of h.1 h.2)
theorem partedOn : PartedOnA (moulin JCode.entry) JCode.entry reductionOnP :=
  blindOn.elim fun _ h => partedA_on (fun i => (carried i).1) tidy (parted_of h.1 h.2)
end Threshold.Moulin.Adaptive
