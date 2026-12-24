import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runNB1_0 : setupNB.run 176 [13382 * 10 ^ 34, 14013 * 10 ^ 34] 16 (-277568) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB1_1 : setupNB.run 176 [54143 * 10 ^ 32, 56264 * 10 ^ 32] 16 (-255040) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB1_2 : setupNB.run 176 [96903 * 10 ^ 31, 97840 * 10 ^ 31] 16 (-232512) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB1_3 : setupNB.run 176 [15006 * 10 ^ 33, 15177 * 10 ^ 33] 16 (-209984) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB1_4 : setupNB.run 176 [32193 * 10 ^ 34, 32368 * 10 ^ 34] 16 (-187456) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB1_5 : setupNB.run 176 [18775 * 10 ^ 35, 18942 * 10 ^ 35] 13 (-164928) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB1_6 : setupNB.run 64 [20296 * 10 ^ 36, 20339 * 10 ^ 36] 16 (-146624) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB1_7 : setupNB.run 64 [12439 * 10 ^ 37, 12254 * 10 ^ 37] 16 (-124096) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB1_8 : setupNB.run 64 [49618 * 10 ^ 37, 49184 * 10 ^ 37] 16 (-101568) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB1_9 : setupNB.run 64 [17337 * 10 ^ 38, 17444 * 10 ^ 38] 16 (-79040) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB1_10 : setupNB.run 64 [45119 * 10 ^ 38, 44969 * 10 ^ 38] 16 (-56512) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB1_11 : setupNB.run 64 [69192 * 10 ^ 38, 68317 * 10 ^ 38] 16 (-33984) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB1_12 : setupNB.run 64 [76495 * 10 ^ 38, 76340 * 10 ^ 38] 16 (-11456) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsNB1 : List Seg := [
  ⟨176, 16, -277568, [13382 * 10 ^ 34, 14013 * 10 ^ 34]⟩,
  ⟨176, 16, -255040, [54143 * 10 ^ 32, 56264 * 10 ^ 32]⟩,
  ⟨176, 16, -232512, [96903 * 10 ^ 31, 97840 * 10 ^ 31]⟩,
  ⟨176, 16, -209984, [15006 * 10 ^ 33, 15177 * 10 ^ 33]⟩,
  ⟨176, 16, -187456, [32193 * 10 ^ 34, 32368 * 10 ^ 34]⟩,
  ⟨176, 13, -164928, [18775 * 10 ^ 35, 18942 * 10 ^ 35]⟩,
  ⟨64, 16, -146624, [20296 * 10 ^ 36, 20339 * 10 ^ 36]⟩,
  ⟨64, 16, -124096, [12439 * 10 ^ 37, 12254 * 10 ^ 37]⟩,
  ⟨64, 16, -101568, [49618 * 10 ^ 37, 49184 * 10 ^ 37]⟩,
  ⟨64, 16, -79040, [17337 * 10 ^ 38, 17444 * 10 ^ 38]⟩,
  ⟨64, 16, -56512, [45119 * 10 ^ 38, 44969 * 10 ^ 38]⟩,
  ⟨64, 16, -33984, [69192 * 10 ^ 38, 68317 * 10 ^ 38]⟩,
  ⟨64, 16, -11456, [76495 * 10 ^ 38, 76340 * 10 ^ 38]⟩]
theorem goodNB1 : Good setupNB segsNB1 :=
  ⟨runNB1_0, runNB1_1, runNB1_2, runNB1_3, runNB1_4, runNB1_5, runNB1_6, runNB1_7, runNB1_8, runNB1_9, runNB1_10, runNB1_11, runNB1_12, trivial⟩
end MoulinTables.Moment
