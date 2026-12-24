import AdaptiveBinary.SeedJoin
import AdaptiveBinary.End
import Adaptive.SeedTop
/-! The end theorems on machine code, where a corruption reveals the coins of make. -/
namespace Threshold.Moulin.Adaptive
open Lang Processor On

noncomputable def reductionOnD := liftA (answer (shows JCode.entry)) id (reduceD (fun e => On.opened (JCode.entry e)) fits)
/-- **Unforgeability on the binaries, where a corruption reveals the coins of make.** -/
theorem secureOnS : SecureOnS (moulin JCode.entry) JCode.entry reductionOnD :=
  blindOn.elim fun _ h => secureS_on (fun i => (carried i).1) tidy (secureS_of h.1 h.2)
noncomputable def reductionOnTD (W : Num → Com) (C : Clock) :=
  liftA (answerT (shows JCode.entry)) id (reduceTD (fun e => On.opened (JCode.entry e)) fits · C) W
/-- **The same with a clock.** -/
theorem secureOnTS : SecureOnTS (moulin JCode.entry) JCode.entry reductionOnTD :=
  blindOn.elim fun _ h => secureTS_on (fun i => (carried i).1) tidy (secureTS_of h.1 h.2)
end Threshold.Moulin.Adaptive
