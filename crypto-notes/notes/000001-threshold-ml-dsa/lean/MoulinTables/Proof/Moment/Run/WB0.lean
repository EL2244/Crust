import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runWB0_0 : setupWB.run 240 [71104 * 10 ^ 5] 16 (-279488) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB0_1 : setupWB.run 240 [75598 * 10 ^ 18] 16 (-248768) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB0_2 : setupWB.run 240 [45467 * 10 ^ 26] 12 (-218048) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB0_3 : setupWB.run 80 [13069 * 10 ^ 34] 16 (-195008) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB0_4 : setupWB.run 80 [17576 * 10 ^ 38] 16 (-164288) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB0_5 : setupWB.run 80 [28709 * 10 ^ 39] 16 (-133568) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB0_6 : setupWB.run 80 [40634 * 10 ^ 38] 11 (-102848) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB0_7 : setupWB.run 48 [19892 * 10 ^ 37] 15 (-81728) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB0_8 : setupWB.run 48 [17974 * 10 ^ 39] 15 (-52928) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB0_9 : setupWB.run 48 [16523 * 10 ^ 40] 15 (-24128) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB0_10 : setupWB.run 48 [10403 * 10 ^ 40] 15 (4672) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB0_11 : setupWB.run 48 [57812 * 10 ^ 38] 15 (33472) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWB0_12 : setupWB.run 48 [75742 * 10 ^ 36] 11 (62272) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsWB0 : List Seg := [
  ⟨240, 16, -279488, [71104 * 10 ^ 5]⟩,
  ⟨240, 16, -248768, [75598 * 10 ^ 18]⟩,
  ⟨240, 12, -218048, [45467 * 10 ^ 26]⟩,
  ⟨80, 16, -195008, [13069 * 10 ^ 34]⟩,
  ⟨80, 16, -164288, [17576 * 10 ^ 38]⟩,
  ⟨80, 16, -133568, [28709 * 10 ^ 39]⟩,
  ⟨80, 11, -102848, [40634 * 10 ^ 38]⟩,
  ⟨48, 15, -81728, [19892 * 10 ^ 37]⟩,
  ⟨48, 15, -52928, [17974 * 10 ^ 39]⟩,
  ⟨48, 15, -24128, [16523 * 10 ^ 40]⟩,
  ⟨48, 15, 4672, [10403 * 10 ^ 40]⟩,
  ⟨48, 15, 33472, [57812 * 10 ^ 38]⟩,
  ⟨48, 11, 62272, [75742 * 10 ^ 36]⟩]
theorem goodWB0 : Good setupWB segsWB0 :=
  ⟨runWB0_0, runWB0_1, runWB0_2, runWB0_3, runWB0_4, runWB0_5, runWB0_6, runWB0_7, runWB0_8, runWB0_9, runWB0_10, runWB0_11, runWB0_12, trivial⟩
end MoulinTables.Moment
