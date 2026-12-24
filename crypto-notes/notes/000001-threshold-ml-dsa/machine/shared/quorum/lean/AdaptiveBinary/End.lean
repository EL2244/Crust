import AdaptiveBinary.Join
import Adaptive.End
import MoulinBinary.End
/-! The end theorems under adaptive corruption on machine code: x86-64 and AArch64 in one game. -/
namespace Threshold.Moulin.Adaptive
open Lang Processor On

/-- The program that shows its lengths first. -/
theorem blindOn : ∃ Rep, Refines (fun e => On.opened (JCode.entry e)) fits Rep ∧ Blind Rep := refines.elim fun _ h => refines_blind (refines_opened h.1)
noncomputable def reductionOn := liftA (answer (shows JCode.entry)) id (reduce (fun e => On.opened (JCode.entry e)) fits)
/-- **Unforgeability under adaptive corruption, on the binaries.** -/
theorem secureOn : SecureOnA (moulin JCode.entry) JCode.entry reductionOn :=
  blindOn.elim fun _ h => secureA_on (fun i => (carried i).1) tidy (secure_of h.1 h.2)
end Threshold.Moulin.Adaptive
