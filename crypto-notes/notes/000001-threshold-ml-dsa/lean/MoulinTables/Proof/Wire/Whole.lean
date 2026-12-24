import MoulinTables.Proof.Wire.Pads
import MoulinTables.Proof.Wire.Locks
import MoulinTables.Proof.Wire.Ends

/-! # The step from messages to the ideal steps -/
namespace MoulinTables.Wire

theorem translates : Translates := translates_of stepPads stepLocks stepEnds
theorem onMessages (u : Unforgeable) : UnforgeableOnMessages := onMessages_of translates translatorCalls u
theorem numbersOnMessages (u : InNumbers) : NumbersOnMessages := numbers_of translates translatorCalls u

end MoulinTables.Wire
