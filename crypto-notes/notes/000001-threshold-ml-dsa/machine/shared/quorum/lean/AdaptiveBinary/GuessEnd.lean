import AdaptiveBinary.GuessJoin
import MoulinBinary.End
/-! The end theorems on machine code, for corruption among a list of families. -/
namespace Threshold.Moulin.Guess
open Lang Processor On
theorem secureOn : SecureOn (moulin JCode.entry) JCode.entry (reduceOn (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => Guess.secure_on (fun i => (carried i).1) h.1 tidy
theorem secureOnT : SecureOnT (moulin JCode.entry) JCode.entry (reduceOnT (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => Guess.secure_onT (fun i => (carried i).1) h.1 tidy
theorem secureOnQ : SecureOnQ (moulin JCode.entry) JCode.entry (reduceOnQ (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => Guess.secure_onQ (fun i => (carried i).1) h.1 tidy
theorem secureOnTQ : SecureOnTQ (moulin JCode.entry) JCode.entry (reduceOnTQ (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => Guess.secure_onTQ (fun i => (carried i).1) h.1 tidy
end Threshold.Moulin.Guess
