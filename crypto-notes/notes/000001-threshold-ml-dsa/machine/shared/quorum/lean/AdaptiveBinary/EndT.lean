import AdaptiveBinary.End
import Adaptive.EndT
/-! The end theorem with a clock, under adaptive corruption, on machine code. -/
namespace Threshold.Moulin.Adaptive
open Lang Processor On

noncomputable def reductionOnT (W : Num → Com) (C : Clock) :=
  liftA (answerT (shows JCode.entry)) id (Adaptive.reduceT (fun e => On.opened (JCode.entry e)) fits · C) W
/-- **Unforgeability with a clock under adaptive corruption, on the binaries.** -/
theorem secureOnT : SecureOnTA (moulin JCode.entry) JCode.entry reductionOnT :=
  blindOn.elim fun _ h => secureTA_on (fun i => (carried i).1) tidy (Adaptive.secureT_of h.1 h.2)
end Threshold.Moulin.Adaptive
