import Reshare.Statement.Rooms
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

/-! Version 0 holds a secret, and version 1 is the record after its erasure. Each control takes one part of the rule out. -/

namespace Reshare.Rooms.Witness

def holds (v : Fin 2) : Finset Unit := if v = 0 then {()} else ∅

abbrev St := State (Fin 2) Unit

def write (v : Fin 2) : List (Act (Fin 2)) := [.fill v, .set, .set, .clear]

def serves (st : St) : Bool := match st.phase with | .idle _ => true | _ => false

/-- The host serves the erased version, and bytes of the secret are left. -/
def left (st : St) : Bool := serves st && decide (st.served = some 1 ∧ ∃ r, () ∈ st.left r)

/-- The host serves, and holds no version. -/
def lost (st : St) : Bool := serves st && decide (st.served = none)

/-- Each kind of write is cut once, and the erasure ends. -/
theorem moves : (run holds full start (write 0 ++ [.cutFill 0, .start true (some false), .set, .set, .clear, .fill 1,
    .cutSet, .start false (some true), .set, .cutSet, .start false (some true), .set, .set, .cutClear,
    .start true (some true), .set, .set, .clear])).any
      (fun st => serves st && decide (st.served = some 1) && !left st) = true := by decide

theorem left_without_waits :
    (run holds { full with waits := false } start [.fill 0, .set, .set, .fill 1, .set, .set]).any left = true := by decide

theorem lost_without_beside : (run holds { full with beside := false } start
    (write 0 ++ [.cutFill 0, .start true (some false), .set, .set, .clear])).any lost = true := by decide

/-- Two whole cells fail to load for a time. Under the whole rule, cuts alone never leave both cells unsure to read. -/
theorem lost_without_stops : (run holds { full with stops := false } start
    (write 0 ++ [.crash, .blind, .set, .set, .clear])).any lost = true := by decide

/-- A torn cell reads as the new string, the old room is cleared, and the old string returns. -/
theorem lost_without_again : (run holds { full with again := false } start
    (write 0 ++ [.fill 1, .cutSet, .start false (some true), .clear, .crash, .start true (some false), .clear])).any
      lost = true := by decide

/-- A torn cell reads once, the start writes the other cell first, and this write is cut: no cell is sure to read. -/
theorem stuck_without_ownFirst : (run holds { full with ownFirst := false } start
    (write 0 ++ [.fill 1, .cutSet, .start false (some true), .cutSet])).any
      (fun st => decide (∀ c, (st.may c).card = 2)) = true := by decide

/-- The limit: under the whole rule the last write to each cell can be cut. One cell is then sure to read only because a
cut write of the string that it holds leaves it whole. -/
theorem both_cut : (run holds full start [.fill 0, .cutSet, .start true none, .cutSet]).any
    (fun st => decide ((st.may false).card = 2 ∧ st.may true = {none} ∧ st.phase = .down)) = true := by decide

end Reshare.Rooms.Witness
