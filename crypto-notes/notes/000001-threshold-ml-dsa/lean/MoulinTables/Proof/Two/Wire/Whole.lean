import MoulinTables.Proof.Two.Wire.Pads
import MoulinTables.Proof.Two.Wire.Locks.Whole
import MoulinTables.Proof.Two.Wire.Ends
import MoulinTables.Proof.Two.Wire.Calls

/-! # Messages in two rounds: the steps joined -/
namespace MoulinTables.Two.Wire

theorem translates : Translates := translates_of stepPads stepLocks stepEnds
theorem onMessages (u : Unforgeable) : UnforgeableOnMessages := onMessages_of translates translatorCalls u
theorem numbersOnMessages (u : InNumbers) : NumbersOnMessages := numbers_of translates translatorCalls u

end MoulinTables.Two.Wire
