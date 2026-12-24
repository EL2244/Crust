import Reshare.Statement.Erase
import Mathlib.Data.Fintype.Basic

/-! Runs with two committees of three among four parties, at threshold two. -/

namespace Reshare.Erase.Witness

/-- Party 0 leaves and party 3 joins. -/
def setup : Setup (Fin 2) (Fin 4) where
  member k := if k = 0 then {0, 1, 2} else {1, 2, 3}
  order k := k.val
  T _ := 2
  f _ := 1

/-- Holders, faulty places and exposed places of both committees. -/
def counts (st : State (Fin 2) (Fin 4)) : List ℕ :=
  [(holders setup st 0).card, (holders setup st 1).card, (faulty setup st 0).card,
    (faulty setup st 1).card, (exposed setup st 0).card, (exposed setup st 1).card]

/-- All new places store and echo, two get the mark, and all see the trigger. One place of each
committee is read, the new one after the trigger. -/
def calm : List (Action (Fin 2) (Fin 4)) :=
  [.read 0 0, .compute 1 1, .compute 1 2, .compute 1 3, .store 1 1, .store 1 2, .store 1 3,
    .echo 1 1, .echo 1 2, .echo 1 3, .mark 1 1, .mark 1 2, .certify 1, .read 1 3,
    .see 1 0, .see 1 1, .see 1 2]

/-- The rule lets the key move within the premises. -/
theorem moves :
    (run setup true (start 0) calm).map counts = some [0, 3, 0, 0, 1, 1] := by decide

/-- One new place stores, one is controlled, and the third never gets its share. -/
def hasty : List (Action (Fin 2) (Fin 4)) :=
  [.compute 1 1, .store 1 1, .control 1 3, .certify 1, .see 1 0, .see 1 1, .see 1 2]

/-- With no mark the key is lost beside one faulty place. -/
theorem lost_without_mark :
    (run setup false (start 0) hasty).map counts = some [0, 1, 0, 1, 0, 1] := by decide

/-- The rule refuses that run. -/
theorem refused_with_mark : (run setup true (start 0) hasty).isNone = true := by decide

/-- A place is read before it has a share, its echo is forged, and another loses its disk. -/
def readEarly : List (Action (Fin 2) (Fin 4)) :=
  [.read 1 3, .falseEcho 1 3, .compute 1 1, .compute 1 2, .store 1 1, .store 1 2, .echo 1 1,
    .echo 1 2, .mark 1 1, .certify 1, .see 1 0, .see 1 1, .see 1 2, .loseDisk 1 2]

/-- An early read must count as a fault: one holder is left, with one lost disk and one read. -/
theorem early_read_counts :
    (run setup true (start 0) readEarly).map counts = some [0, 1, 0, 2, 0, 1] := by decide

/-- The bound on exposed places is needed: reads of two parties forge a trigger, and no holder is left. -/
theorem lost_by_forgery :
    (run setup true (start 0) [.read 0 0, .read 0 1, .read 1 1, .forge 1 0, .see 1 0, .see 1 1, .see 1 2]).map
      counts = some [0, 0, 0, 1, 2, 1] := by decide

end Reshare.Erase.Witness
