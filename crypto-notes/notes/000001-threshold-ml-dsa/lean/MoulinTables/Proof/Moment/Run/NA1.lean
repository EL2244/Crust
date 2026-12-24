import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runNA1_0 : setupNA.run 32 [51111 * 10 ^ 38, 48740 * 10 ^ 38, 47100 * 10 ^ 38, 46321 * 10 ^ 38] 9 (-398528) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA1_1 : setupNA.run 32 [53694 * 10 ^ 38, 53791 * 10 ^ 38, 53655 * 10 ^ 38, 53600 * 10 ^ 38] 9 (-385856) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA1_2 : setupNA.run 32 [31515 * 10 ^ 38, 32113 * 10 ^ 38, 32388 * 10 ^ 38, 32537 * 10 ^ 38] 9 (-373184) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA1_3 : setupNA.run 32 [11480 * 10 ^ 38, 11761 * 10 ^ 38, 11900 * 10 ^ 38, 11975 * 10 ^ 38] 9 (-360512) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA1_4 : setupNA.run 32 [29541 * 10 ^ 37, 30320 * 10 ^ 37, 30709 * 10 ^ 37, 30919 * 10 ^ 37] 9 (-347840) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA1_5 : setupNA.run 32 [59548 * 10 ^ 36, 61170 * 10 ^ 36, 61982 * 10 ^ 36, 62419 * 10 ^ 36] 9 (-335168) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA1_6 : setupNA.run 32 [97897 * 10 ^ 35, 10058 * 10 ^ 36, 10192 * 10 ^ 36, 10264 * 10 ^ 36] 8 (-322496) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA1_7 : setupNA.run 176 [24884 * 10 ^ 35, 25540 * 10 ^ 35, 25868 * 10 ^ 35, 26045 * 10 ^ 35] 16 (-311232) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA1_8 : setupNA.run 176 [73899 * 10 ^ 33, 75896 * 10 ^ 33, 76896 * 10 ^ 33, 77434 * 10 ^ 33] 16 (-288704) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA1_9 : setupNA.run 176 [18781 * 10 ^ 32, 19257 * 10 ^ 32, 19493 * 10 ^ 32, 19619 * 10 ^ 32] 16 (-266176) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA1_10 : setupNA.run 176 [86746 * 10 ^ 31, 86439 * 10 ^ 31, 85606 * 10 ^ 31, 85213 * 10 ^ 31] 16 (-243648) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA1_11 : setupNA.run 176 [16282 * 10 ^ 33, 16003 * 10 ^ 33, 15721 * 10 ^ 33, 15582 * 10 ^ 33] 16 (-221120) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsNA1 : List Seg := [
  ⟨32, 9, -398528, [51111 * 10 ^ 38, 48740 * 10 ^ 38, 47100 * 10 ^ 38, 46321 * 10 ^ 38]⟩,
  ⟨32, 9, -385856, [53694 * 10 ^ 38, 53791 * 10 ^ 38, 53655 * 10 ^ 38, 53600 * 10 ^ 38]⟩,
  ⟨32, 9, -373184, [31515 * 10 ^ 38, 32113 * 10 ^ 38, 32388 * 10 ^ 38, 32537 * 10 ^ 38]⟩,
  ⟨32, 9, -360512, [11480 * 10 ^ 38, 11761 * 10 ^ 38, 11900 * 10 ^ 38, 11975 * 10 ^ 38]⟩,
  ⟨32, 9, -347840, [29541 * 10 ^ 37, 30320 * 10 ^ 37, 30709 * 10 ^ 37, 30919 * 10 ^ 37]⟩,
  ⟨32, 9, -335168, [59548 * 10 ^ 36, 61170 * 10 ^ 36, 61982 * 10 ^ 36, 62419 * 10 ^ 36]⟩,
  ⟨32, 8, -322496, [97897 * 10 ^ 35, 10058 * 10 ^ 36, 10192 * 10 ^ 36, 10264 * 10 ^ 36]⟩,
  ⟨176, 16, -311232, [24884 * 10 ^ 35, 25540 * 10 ^ 35, 25868 * 10 ^ 35, 26045 * 10 ^ 35]⟩,
  ⟨176, 16, -288704, [73899 * 10 ^ 33, 75896 * 10 ^ 33, 76896 * 10 ^ 33, 77434 * 10 ^ 33]⟩,
  ⟨176, 16, -266176, [18781 * 10 ^ 32, 19257 * 10 ^ 32, 19493 * 10 ^ 32, 19619 * 10 ^ 32]⟩,
  ⟨176, 16, -243648, [86746 * 10 ^ 31, 86439 * 10 ^ 31, 85606 * 10 ^ 31, 85213 * 10 ^ 31]⟩,
  ⟨176, 16, -221120, [16282 * 10 ^ 33, 16003 * 10 ^ 33, 15721 * 10 ^ 33, 15582 * 10 ^ 33]⟩]
theorem goodNA1 : Good setupNA segsNA1 :=
  ⟨runNA1_0, runNA1_1, runNA1_2, runNA1_3, runNA1_4, runNA1_5, runNA1_6, runNA1_7, runNA1_8, runNA1_9, runNA1_10, runNA1_11, trivial⟩
end MoulinTables.Moment
