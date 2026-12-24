import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runNA4_0 : setupNA.run 176 [26330 * 10 ^ 34, 25752 * 10 ^ 34, 25219 * 10 ^ 34, 24968 * 10 ^ 34] 16 (170304) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA4_1 : setupNA.run 176 [26894 * 10 ^ 33, 26707 * 10 ^ 33, 26397 * 10 ^ 33, 26249 * 10 ^ 33] 16 (192832) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA4_2 : setupNA.run 176 [22977 * 10 ^ 32, 22612 * 10 ^ 32, 22241 * 10 ^ 32, 22058 * 10 ^ 32] 16 (215360) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA4_3 : setupNA.run 176 [75105 * 10 ^ 31, 72428 * 10 ^ 31, 70646 * 10 ^ 31, 69777 * 10 ^ 31] 16 (237888) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA4_4 : setupNA.run 176 [26398 * 10 ^ 33, 25295 * 10 ^ 33, 24570 * 10 ^ 33, 24215 * 10 ^ 33] 16 (260416) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA4_5 : setupNA.run 176 [10098 * 10 ^ 35, 96869 * 10 ^ 34, 94175 * 10 ^ 34, 92854 * 10 ^ 34] 16 (282944) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA4_6 : setupNA.run 176 [19112 * 10 ^ 35, 18336 * 10 ^ 35, 17826 * 10 ^ 35, 17576 * 10 ^ 35] 5 (305472) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA4_7 : setupNA.run 32 [14321 * 10 ^ 36, 13718 * 10 ^ 36, 13323 * 10 ^ 36, 13129 * 10 ^ 36] 9 (312512) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA4_8 : setupNA.run 32 [81270 * 10 ^ 36, 77883 * 10 ^ 36, 75660 * 10 ^ 36, 74571 * 10 ^ 36] 9 (325184) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA4_9 : setupNA.run 32 [38606 * 10 ^ 37, 37052 * 10 ^ 37, 36030 * 10 ^ 37, 35529 * 10 ^ 37] 9 (337856) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA4_10 : setupNA.run 32 [14130 * 10 ^ 38, 13600 * 10 ^ 38, 13250 * 10 ^ 38, 13078 * 10 ^ 38] 9 (350528) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA4_11 : setupNA.run 32 [35752 * 10 ^ 38, 34645 * 10 ^ 38, 33888 * 10 ^ 38, 33517 * 10 ^ 38] 9 (363200) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsNA4 : List Seg := [
  ⟨176, 16, 170304, [26330 * 10 ^ 34, 25752 * 10 ^ 34, 25219 * 10 ^ 34, 24968 * 10 ^ 34]⟩,
  ⟨176, 16, 192832, [26894 * 10 ^ 33, 26707 * 10 ^ 33, 26397 * 10 ^ 33, 26249 * 10 ^ 33]⟩,
  ⟨176, 16, 215360, [22977 * 10 ^ 32, 22612 * 10 ^ 32, 22241 * 10 ^ 32, 22058 * 10 ^ 32]⟩,
  ⟨176, 16, 237888, [75105 * 10 ^ 31, 72428 * 10 ^ 31, 70646 * 10 ^ 31, 69777 * 10 ^ 31]⟩,
  ⟨176, 16, 260416, [26398 * 10 ^ 33, 25295 * 10 ^ 33, 24570 * 10 ^ 33, 24215 * 10 ^ 33]⟩,
  ⟨176, 16, 282944, [10098 * 10 ^ 35, 96869 * 10 ^ 34, 94175 * 10 ^ 34, 92854 * 10 ^ 34]⟩,
  ⟨176, 5, 305472, [19112 * 10 ^ 35, 18336 * 10 ^ 35, 17826 * 10 ^ 35, 17576 * 10 ^ 35]⟩,
  ⟨32, 9, 312512, [14321 * 10 ^ 36, 13718 * 10 ^ 36, 13323 * 10 ^ 36, 13129 * 10 ^ 36]⟩,
  ⟨32, 9, 325184, [81270 * 10 ^ 36, 77883 * 10 ^ 36, 75660 * 10 ^ 36, 74571 * 10 ^ 36]⟩,
  ⟨32, 9, 337856, [38606 * 10 ^ 37, 37052 * 10 ^ 37, 36030 * 10 ^ 37, 35529 * 10 ^ 37]⟩,
  ⟨32, 9, 350528, [14130 * 10 ^ 38, 13600 * 10 ^ 38, 13250 * 10 ^ 38, 13078 * 10 ^ 38]⟩,
  ⟨32, 9, 363200, [35752 * 10 ^ 38, 34645 * 10 ^ 38, 33888 * 10 ^ 38, 33517 * 10 ^ 38]⟩]
theorem goodNA4 : Good setupNA segsNA4 :=
  ⟨runNA4_0, runNA4_1, runNA4_2, runNA4_3, runNA4_4, runNA4_5, runNA4_6, runNA4_7, runNA4_8, runNA4_9, runNA4_10, runNA4_11, trivial⟩
end MoulinTables.Moment
