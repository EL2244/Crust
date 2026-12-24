import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runNB2_0 : setupNB.run 64 [71698 * 10 ^ 38, 71961 * 10 ^ 38] 16 (11072) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB2_1 : setupNB.run 64 [45146 * 10 ^ 38, 44733 * 10 ^ 38] 16 (33600) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB2_2 : setupNB.run 64 [17091 * 10 ^ 38, 16889 * 10 ^ 38] 16 (56128) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB2_3 : setupNB.run 64 [52039 * 10 ^ 37, 52298 * 10 ^ 37] 16 (78656) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB2_4 : setupNB.run 64 [13241 * 10 ^ 37, 13279 * 10 ^ 37] 16 (101184) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB2_5 : setupNB.run 64 [20333 * 10 ^ 36, 20017 * 10 ^ 36] 16 (123712) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB2_6 : setupNB.run 64 [59901 * 10 ^ 33, 77220 * 10 ^ 33] 1 (146240) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB2_7 : setupNB.run 176 [20253 * 10 ^ 35, 19830 * 10 ^ 35] 16 (147648) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB2_8 : setupNB.run 176 [13210 * 10 ^ 34, 13185 * 10 ^ 34] 16 (170176) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB2_9 : setupNB.run 176 [85249 * 10 ^ 32, 86358 * 10 ^ 32] 16 (192704) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB2_10 : setupNB.run 176 [10969 * 10 ^ 32, 10726 * 10 ^ 32] 16 (215232) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB2_11 : setupNB.run 176 [99101 * 10 ^ 32, 95009 * 10 ^ 32] 16 (237760) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB2_12 : setupNB.run 176 [14446 * 10 ^ 34, 13775 * 10 ^ 34] 13 (260288) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsNB2 : List Seg := [
  ⟨64, 16, 11072, [71698 * 10 ^ 38, 71961 * 10 ^ 38]⟩,
  ⟨64, 16, 33600, [45146 * 10 ^ 38, 44733 * 10 ^ 38]⟩,
  ⟨64, 16, 56128, [17091 * 10 ^ 38, 16889 * 10 ^ 38]⟩,
  ⟨64, 16, 78656, [52039 * 10 ^ 37, 52298 * 10 ^ 37]⟩,
  ⟨64, 16, 101184, [13241 * 10 ^ 37, 13279 * 10 ^ 37]⟩,
  ⟨64, 16, 123712, [20333 * 10 ^ 36, 20017 * 10 ^ 36]⟩,
  ⟨64, 1, 146240, [59901 * 10 ^ 33, 77220 * 10 ^ 33]⟩,
  ⟨176, 16, 147648, [20253 * 10 ^ 35, 19830 * 10 ^ 35]⟩,
  ⟨176, 16, 170176, [13210 * 10 ^ 34, 13185 * 10 ^ 34]⟩,
  ⟨176, 16, 192704, [85249 * 10 ^ 32, 86358 * 10 ^ 32]⟩,
  ⟨176, 16, 215232, [10969 * 10 ^ 32, 10726 * 10 ^ 32]⟩,
  ⟨176, 16, 237760, [99101 * 10 ^ 32, 95009 * 10 ^ 32]⟩,
  ⟨176, 13, 260288, [14446 * 10 ^ 34, 13775 * 10 ^ 34]⟩]
theorem goodNB2 : Good setupNB segsNB2 :=
  ⟨runNB2_0, runNB2_1, runNB2_2, runNB2_3, runNB2_4, runNB2_5, runNB2_6, runNB2_7, runNB2_8, runNB2_9, runNB2_10, runNB2_11, runNB2_12, trivial⟩
end MoulinTables.Moment
