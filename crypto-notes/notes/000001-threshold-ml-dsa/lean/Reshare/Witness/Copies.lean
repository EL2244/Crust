import Reshare.Statement.Copies

/-! A record, its backup and a copy of the backup. Each control takes one part of the rule out. -/

namespace Reshare.Copies.Witness

def made : List Act := [.name 0 1, .copy 0 1, .name 1 2, .copy 1 2, .crash, .start 0, .start 1, .start 2]

theorem moves : (run full start (made ++ [.erase 2, .unname 1 2, .erase 1, .unname 0 1, .erase 0, .tell])).any
    (fun st => st.told) = true := by decide

theorem left_without_named : (run { full with named := false } start [.copy 0 1, .erase 0, .tell]).any
    (fun st => st.told && st.holds 1) = true := by decide

theorem left_without_empty : (run { full with empty := false } start [.name 0 1, .copy 0 1, .unname 0 1, .erase 0, .tell]).any
    (fun st => st.told && st.holds 1) = true := by decide

theorem left_without_deep : (run { full with deep := false } start (made ++ [.erase 1, .unname 0 1, .erase 0, .tell])).any
    (fun st => st.told && st.holds 2) = true := by decide

end Reshare.Copies.Witness
