import Reshare.Statement.Space
import Mathlib.Data.Fintype.Basic

/-! Two objects that take one block in turn. Each control takes one part of the rule out. -/

namespace Reshare.Space.Witness

/-- Object 0 names blocks 0 and 1, and object 1 names blocks 1 and 2. -/
def space (o : Fin 2) : Finset (Fin 3) := if o = 0 then {0, 1} else {1, 2}

abbrev Steps := Act (Fin 2) (Fin 3)

/-- The erasure of object 0 was told, and secret bytes of it are left. -/
def left (st : State (Fin 2) (Fin 3)) : Bool := st.told 0 && decide (∃ b, st.block b = some 0)

/-- An object with no cause has lost a block. -/
def lost (st : State (Fin 2) (Fin 3)) : Bool :=
  decide (∃ o b, st.cause o = false ∧ st.wrote o b = true ∧ st.block b ≠ some o)

def erase : List Steps := [.clearAll 0, .remove 0, .flush 0, .tell 0]

/-- Two versions, a cut clearing and a removal that comes back; then the second object takes the block. -/
theorem moves : (run space full start ([.reserve 0, .write 0 0, .write 0 1, .crash, .cause 0, .clearOne 0 0,
    .clearAll 0, .remove 0, .revive 0] ++ erase ++ [.reserve 1, .write 1 1])).any
      (fun st => st.told 0 && decide (st.block 1 = some 1) && !left st && !lost st) = true := by decide

/-- A copy beside the named space. -/
def beside : List Steps := [.reserve 0, .write 0 2, .crash, .write 0 0, .cause 0] ++ erase
theorem left_without_inside : (run space { full with inside := false } start beside).any left = true ∧
    (run space full start beside).isNone = true := by decide

/-- The entry goes after a cut clearing. -/
def early : List Steps := [.reserve 0, .write 0 0, .write 0 1, .cause 0, .clearOne 0 0, .remove 0, .flush 0, .tell 0]
theorem left_without_last : (run space { full with last := false } start early).any left = true ∧
    (run space full start early).isNone = true := by decide

/-- A run that is still alive writes between the clearing and the removal. -/
def late : List Steps := [.reserve 0, .cause 0, .clearAll 0, .write 0 0, .remove 0, .flush 0, .tell 0]
theorem left_without_closed : (run space { full with closed := false } start late).any left = true ∧
    (run space full start late).isNone = true := by decide

/-- An entry fails to load, and another object takes its space. -/
def overlooked : List Steps := [.reserve 0, .cause 0, .reserve 1, .write 1 1, .clearAll 0]
theorem lost_without_stands : (run space { full with stands := false } start overlooked).any lost = true ∧
    (run space full start overlooked).isNone = true := by decide

/-- A removal reads as done, another object takes the space, and the entry comes back. -/
def returned : List Steps := [.reserve 0, .cause 0, .clearAll 0, .remove 0, .reserve 1, .write 1 1, .revive 0, .clearAll 0]
theorem lost_without_flush : (run space { full with flushed := false } start returned).any lost = true ∧
    (run space full start returned).isNone = true := by decide

end Reshare.Space.Witness
