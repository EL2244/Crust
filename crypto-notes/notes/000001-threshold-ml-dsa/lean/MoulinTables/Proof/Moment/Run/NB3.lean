import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runNB3_0 : setupNB.run 64 [63551 * 10 ^ 35, 60286 * 10 ^ 35] 16 (278592) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB3_1 : setupNB.run 64 [24909 * 10 ^ 37, 23703 * 10 ^ 37] 16 (301120) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB3_2 : setupNB.run 64 [23469 * 10 ^ 38, 22649 * 10 ^ 38] 16 (323648) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB3_3 : setupNB.run 64 [34707 * 10 ^ 38, 35598 * 10 ^ 38] 16 (346176) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB3_4 : setupNB.run 64 [84864 * 10 ^ 37, 11940 * 10 ^ 38] 16 (368704) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB3_5 : setupNB.run 64 [44851 * 10 ^ 36, 24572 * 10 ^ 37] 16 (391232) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB3_6 : setupNB.run 64 [85759 * 10 ^ 34, 97853 * 10 ^ 36] 16 (413760) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB3_7 : setupNB.run 64 [68683 * 10 ^ 32, 36527 * 10 ^ 36] 16 (436288) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB3_8 : setupNB.run 64 [17543 * 10 ^ 30, 61957 * 10 ^ 35] 16 (458816) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB3_9 : setupNB.run 64 [11452 * 10 ^ 27, 30966 * 10 ^ 34] 8 (481344) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB3_10 : setupNB.run 44 [12902 * 10 ^ 25, 30011 * 10 ^ 33] 14 (492608) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB3_11 : setupNB.run 44 [30444 * 10 ^ 21, 43056 * 10 ^ 31] 14 (512320) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsNB3 : List Seg := [
  ⟨64, 16, 278592, [63551 * 10 ^ 35, 60286 * 10 ^ 35]⟩,
  ⟨64, 16, 301120, [24909 * 10 ^ 37, 23703 * 10 ^ 37]⟩,
  ⟨64, 16, 323648, [23469 * 10 ^ 38, 22649 * 10 ^ 38]⟩,
  ⟨64, 16, 346176, [34707 * 10 ^ 38, 35598 * 10 ^ 38]⟩,
  ⟨64, 16, 368704, [84864 * 10 ^ 37, 11940 * 10 ^ 38]⟩,
  ⟨64, 16, 391232, [44851 * 10 ^ 36, 24572 * 10 ^ 37]⟩,
  ⟨64, 16, 413760, [85759 * 10 ^ 34, 97853 * 10 ^ 36]⟩,
  ⟨64, 16, 436288, [68683 * 10 ^ 32, 36527 * 10 ^ 36]⟩,
  ⟨64, 16, 458816, [17543 * 10 ^ 30, 61957 * 10 ^ 35]⟩,
  ⟨64, 8, 481344, [11452 * 10 ^ 27, 30966 * 10 ^ 34]⟩,
  ⟨44, 14, 492608, [12902 * 10 ^ 25, 30011 * 10 ^ 33]⟩,
  ⟨44, 14, 512320, [30444 * 10 ^ 21, 43056 * 10 ^ 31]⟩]
theorem goodNB3 : Good setupNB segsNB3 :=
  ⟨runNB3_0, runNB3_1, runNB3_2, runNB3_3, runNB3_4, runNB3_5, runNB3_6, runNB3_7, runNB3_8, runNB3_9, runNB3_10, runNB3_11, trivial⟩
end MoulinTables.Moment
