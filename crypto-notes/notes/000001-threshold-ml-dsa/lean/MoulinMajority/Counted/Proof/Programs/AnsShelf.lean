import MoulinMajority.Counted.Proof.Programs.AnsPrep
open Cost
noncomputable section
set_option exponentiation.threshold 600
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace MoulinMajority.Counted.Programs.Ans
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable
  {w y : Bytes}

theorem pack_inj (h : Cost.pack w = Cost.pack y) : w = y := Inj.out (congrArg num h)
theorem head_iff : headP (Cost.pack y) ↔ y.take 3 = [2, 2, 0] := by
  have b := body_lt y; have p := pack_eq y
  unfold headP cut
  by_cases h : 3 ≤ y.length
  · have := (pack_take h).1
    have k : (y.take 3).length = 3 := List.length_take_of_le h
    refine ⟨fun q => pack_inj ?_, fun q => by rw [q, show Cost.body [2, 2, 0] = 514 from rfl] at this; omega⟩
    rw [pack_eq, k, show Cost.pack [2, 2, 0] = 514 + 2 ^ 24 from rfl]; omega
  · refine ⟨fun q => ?_, fun q => by have := congrArg List.length q; simp at this; omega⟩
    obtain c | c | c : y.length = 0 ∨ y.length = 1 ∨ y.length = 2 := by omega
    all_goals rw [c] at b p; omega
theorem nameKey_eq (h : y.take 3 = [2, 2, 0]) :
    nameKey (cut (Cost.pack y) 536) (bitsOf (Cost.pack y)) = Cost.pack ((y.drop 3).take 64) := by
  have k : 3 ≤ y.length := by have := congrArg List.length h; simp at this; omega
  have d := (pack_take k).2; have s := size_pack y
  unfold nameKey topIf past cut bitsOf
  split_ifs with c
  · have k' : 64 ≤ (y.drop 3).length := by rw [List.length_drop]; omega
    have := (pack_take k').1
    rw [pack_eq (List.take ..), List.length_take_of_le k']; omega
  · have : Cost.pack y < 2 ^ 536 := Nat.size_le.1 (by omega)
    rw [List.take_of_length_le (by rw [List.length_drop]; omega)]; omega
theorem restN_eq : restN (Cost.pack y) = Cost.pack (y.drop 67) := by
  have s := size_pack y
  unfold restN restOf past bitsOf
  split_ifs with c
  · exact (pack_take (k := 67) (by omega)).2
  · rw [List.drop_of_length_le (by omega)]; rfl

end MoulinMajority.Counted.Programs.Ans
