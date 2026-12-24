import MoulinBinary.End
import Moulin.Blank
/-! Starts of the machine code on a description with a blank key. -/
namespace Threshold.Moulin.On
open Lang Processor

/-- **A start of the machine code that reads a blank key gives an empty reply, reveals nothing, stores no secret and starts no process.** -/
theorem blank_refused (i : Bool) : OnBlank fun e ins => Ran (moulin JCode.entry i) JCode.entry e ins Mute :=
  fun W h d d' j e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 r =>
    have k := Moulin.blank_refused keccakOracle _ (tied_at _) W h d d' j e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 r
    ran_of (carried i).1 (fun z => by subst z; cases r) k k.1
end Threshold.Moulin.On
