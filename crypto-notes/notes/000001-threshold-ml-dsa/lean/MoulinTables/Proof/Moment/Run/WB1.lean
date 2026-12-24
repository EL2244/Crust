import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runWB1_0 : setupWB.run 80 [14750 * 10 ^ 39] 16 (83392) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB1_1 : setupWB.run 80 [18893 * 10 ^ 39] 16 (114112) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB1_2 : setupWB.run 80 [12736 * 10 ^ 37] 16 (144832) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB1_3 : setupWB.run 80 [60888 * 10 ^ 31] 11 (175552) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB1_4 : setupWB.run 120 [17205 * 10 ^ 26] 16 (196672) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB1_5 : setupWB.run 120 [40522 * 10 ^ 15] 16 (227392) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB1_6 : setupWB.run 120 [24949 * 10 ^ 2] 12 (258112) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsWB1 : List Seg := [
  ⟨80, 16, 83392, [14750 * 10 ^ 39]⟩,
  ⟨80, 16, 114112, [18893 * 10 ^ 39]⟩,
  ⟨80, 16, 144832, [12736 * 10 ^ 37]⟩,
  ⟨80, 11, 175552, [60888 * 10 ^ 31]⟩,
  ⟨120, 16, 196672, [17205 * 10 ^ 26]⟩,
  ⟨120, 16, 227392, [40522 * 10 ^ 15]⟩,
  ⟨120, 12, 258112, [24949 * 10 ^ 2]⟩]
theorem goodWB1 : Good setupWB segsWB1 :=
  ⟨runWB1_0, runWB1_1, runWB1_2, runWB1_3, runWB1_4, runWB1_5, runWB1_6, trivial⟩
end MoulinTables.Moment
