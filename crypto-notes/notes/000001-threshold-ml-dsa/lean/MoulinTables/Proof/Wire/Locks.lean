import MoulinTables.Proof.Wire.Locks.Join
import MoulinTables.Proof.Wire.Locks.Swap
import MoulinTables.Proof.Wire.Locks.Forms
import MoulinTables.Proof.Wire.Locks.Moves
import MoulinTables.Proof.Wire.Locks.Rare

/-! # Keys, seeds, streams, locks and showings -/
namespace MoulinTables.Wire

theorem stepLocks : StepLocks := Locks.stepLocks_of Locks.swap Locks.forms Locks.moves Locks.rare

end MoulinTables.Wire
