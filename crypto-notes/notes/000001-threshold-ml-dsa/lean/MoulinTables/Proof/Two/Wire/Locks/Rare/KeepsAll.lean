import MoulinTables.Proof.Two.Wire.Locks.Rare.Keeps
import MoulinTables.Proof.Two.Wire.Locks.Rare.Blind

/-! # The invariant of the last board exists -/
namespace MoulinTables.Two.Wire.Locks.Rare

theorem kept : Kept' := kept_of blind

end MoulinTables.Two.Wire.Locks.Rare
