import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runNA0_0 : setupNA.run 176 [15041 * 10 ^ 4, 14147 * 10 ^ 3, 86017 * 10 ^ 2, 71902 * 10 ^ 2] 16 (-606912) [0, 0, 0, 0] = true := by rw [Setup.run_eq]; decide +kernel
theorem runNA0_1 : setupNA.run 176 [11385 * 10 ^ 11, 11023 * 10 ^ 10, 64389 * 10 ^ 9, 52672 * 10 ^ 9] 16 (-584384) [0, 0, 0, 0] = true := by rw [Setup.run_eq]; decide +kernel
theorem runNA0_2 : setupNA.run 176 [16343 * 10 ^ 17, 17901 * 10 ^ 16, 10575 * 10 ^ 16, 86921 * 10 ^ 15] 16 (-561856) [0, 0, 0, 0] = true := by rw [Setup.run_eq]; decide +kernel
theorem runNA0_3 : setupNA.run 176 [43537 * 10 ^ 22, 55921 * 10 ^ 21, 33462 * 10 ^ 21, 27650 * 10 ^ 21] 16 (-539328) [0, 0, 0, 0] = true := by rw [Setup.run_eq]; decide +kernel
theorem runNA0_4 : setupNA.run 176 [21044 * 10 ^ 27, 33311 * 10 ^ 26, 20258 * 10 ^ 26, 16839 * 10 ^ 26] 16 (-516800) [0, 0, 0, 0] = true := by rw [Setup.run_eq]; decide +kernel
theorem runNA0_5 : setupNA.run 176 [63446 * 10 ^ 30, 12775 * 10 ^ 30, 79235 * 10 ^ 29, 66294 * 10 ^ 29] 14 (-494272) [0, 0, 0, 0] = true := by rw [Setup.run_eq]; decide +kernel
theorem runNA0_6 : setupNA.run 32 [48663 * 10 ^ 32, 11616 * 10 ^ 32, 73246 * 10 ^ 31, 61590 * 10 ^ 31] 9 (-474560) [0, 0, 0, 0] = true := by rw [Setup.run_eq]; decide +kernel
theorem runNA0_7 : setupNA.run 32 [23223 * 10 ^ 34, 70456 * 10 ^ 33, 45726 * 10 ^ 33, 38758 * 10 ^ 33] 9 (-461888) [0, 0, 0, 0] = true := by rw [Setup.run_eq]; decide +kernel
theorem runNA0_8 : setupNA.run 32 [61065 * 10 ^ 35, 24379 * 10 ^ 35, 16593 * 10 ^ 35, 14248 * 10 ^ 35] 9 (-449216) [0, 0, 0, 0] = true := by rw [Setup.run_eq]; decide +kernel
theorem runNA0_9 : setupNA.run 32 [86934 * 10 ^ 36, 46474 * 10 ^ 36, 34174 * 10 ^ 36, 30032 * 10 ^ 36] 9 (-436544) [0, 0, 0, 0] = true := by rw [Setup.run_eq]; decide +kernel
theorem runNA0_10 : setupNA.run 32 [65614 * 10 ^ 37, 45850 * 10 ^ 37, 37417 * 10 ^ 37, 34142 * 10 ^ 37] 9 (-423872) [0, 0, 0, 0] = true := by rw [Setup.run_eq]; decide +kernel
theorem runNA0_11 : setupNA.run 32 [25558 * 10 ^ 38, 21769 * 10 ^ 38, 19662 * 10 ^ 38, 18733 * 10 ^ 38] 9 (-411200) [0, 0, 0, 0] = true := by rw [Setup.run_eq]; decide +kernel
def segsNA0 : List Seg := [
  ⟨176, 16, -606912, [15041 * 10 ^ 4, 14147 * 10 ^ 3, 86017 * 10 ^ 2, 71902 * 10 ^ 2]⟩,
  ⟨176, 16, -584384, [11385 * 10 ^ 11, 11023 * 10 ^ 10, 64389 * 10 ^ 9, 52672 * 10 ^ 9]⟩,
  ⟨176, 16, -561856, [16343 * 10 ^ 17, 17901 * 10 ^ 16, 10575 * 10 ^ 16, 86921 * 10 ^ 15]⟩,
  ⟨176, 16, -539328, [43537 * 10 ^ 22, 55921 * 10 ^ 21, 33462 * 10 ^ 21, 27650 * 10 ^ 21]⟩,
  ⟨176, 16, -516800, [21044 * 10 ^ 27, 33311 * 10 ^ 26, 20258 * 10 ^ 26, 16839 * 10 ^ 26]⟩,
  ⟨176, 14, -494272, [63446 * 10 ^ 30, 12775 * 10 ^ 30, 79235 * 10 ^ 29, 66294 * 10 ^ 29]⟩,
  ⟨32, 9, -474560, [48663 * 10 ^ 32, 11616 * 10 ^ 32, 73246 * 10 ^ 31, 61590 * 10 ^ 31]⟩,
  ⟨32, 9, -461888, [23223 * 10 ^ 34, 70456 * 10 ^ 33, 45726 * 10 ^ 33, 38758 * 10 ^ 33]⟩,
  ⟨32, 9, -449216, [61065 * 10 ^ 35, 24379 * 10 ^ 35, 16593 * 10 ^ 35, 14248 * 10 ^ 35]⟩,
  ⟨32, 9, -436544, [86934 * 10 ^ 36, 46474 * 10 ^ 36, 34174 * 10 ^ 36, 30032 * 10 ^ 36]⟩,
  ⟨32, 9, -423872, [65614 * 10 ^ 37, 45850 * 10 ^ 37, 37417 * 10 ^ 37, 34142 * 10 ^ 37]⟩,
  ⟨32, 9, -411200, [25558 * 10 ^ 38, 21769 * 10 ^ 38, 19662 * 10 ^ 38, 18733 * 10 ^ 38]⟩]
theorem goodNA0 : Good setupNA segsNA0 :=
  ⟨runNA0_0, runNA0_1, runNA0_2, runNA0_3, runNA0_4, runNA0_5, runNA0_6, runNA0_7, runNA0_8, runNA0_9, runNA0_10, runNA0_11, trivial⟩
end MoulinTables.Moment
