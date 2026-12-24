import MoulinTables.Proof.Two.Wire.Locks.Swap
import MoulinTables.Proof.Two.Wire.Locks.Lifts
import MoulinTables.Proof.Two.Wire.Locks.Forms
import MoulinTables.Proof.Two.Wire.Locks.Tables
import MoulinTables.Proof.Two.Wire.Locks.Dead.Late
import MoulinTables.Proof.Two.Wire.Locks.Late.Right
import MoulinTables.Proof.Two.Wire.Locks.Rare.Whole

/-! # From pads to locks, in two rounds -/
namespace MoulinTables.Two.Wire
open Locks

theorem stepLocks : StepLocks :=
  stepLocks_of Swapping.swap (Form.forms lifts) lifts Tables.movesTables Dead.moves_dead Late.movesLate Rare.rare

end MoulinTables.Two.Wire
