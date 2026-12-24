import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runNA5_0 : setupNA.run 32 [55617 * 10 ^ 38, 54856 * 10 ^ 38, 54177 * 10 ^ 38, 53853 * 10 ^ 38] 9 (375872) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA5_1 : setupNA.run 32 [49633 * 10 ^ 38, 51369 * 10 ^ 38, 52039 * 10 ^ 38, 52433 * 10 ^ 38] 9 (388544) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA5_2 : setupNA.run 32 [25332 * 10 ^ 38, 29645 * 10 ^ 38, 32113 * 10 ^ 38, 33572 * 10 ^ 38] 9 (401216) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA5_3 : setupNA.run 32 [77886 * 10 ^ 37, 12092 * 10 ^ 38, 15451 * 10 ^ 38, 17754 * 10 ^ 38] 9 (413888) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA5_4 : setupNA.run 32 [15677 * 10 ^ 37, 42783 * 10 ^ 37, 76890 * 10 ^ 37, 10745 * 10 ^ 38] 9 (426560) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA5_5 : setupNA.run 32 [22796 * 10 ^ 36, 15529 * 10 ^ 37, 47007 * 10 ^ 37, 87673 * 10 ^ 37] 9 (439232) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA5_6 : setupNA.run 32 [24838 * 10 ^ 35, 55588 * 10 ^ 36, 31551 * 10 ^ 37, 82618 * 10 ^ 37] 9 (451904) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA5_7 : setupNA.run 32 [19947 * 10 ^ 34, 17141 * 10 ^ 36, 19254 * 10 ^ 37, 72657 * 10 ^ 37] 9 (464576) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA5_8 : setupNA.run 32 [11255 * 10 ^ 33, 40396 * 10 ^ 35, 92658 * 10 ^ 36, 51167 * 10 ^ 37] 9 (477248) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA5_9 : setupNA.run 32 [42667 * 10 ^ 31, 67380 * 10 ^ 34, 32193 * 10 ^ 36, 26262 * 10 ^ 37] 9 (489920) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA5_10 : setupNA.run 32 [10539 * 10 ^ 30, 75979 * 10 ^ 33, 76620 * 10 ^ 35, 92902 * 10 ^ 36] 9 (502592) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsNA5 : List Seg := [
  ⟨32, 9, 375872, [55617 * 10 ^ 38, 54856 * 10 ^ 38, 54177 * 10 ^ 38, 53853 * 10 ^ 38]⟩,
  ⟨32, 9, 388544, [49633 * 10 ^ 38, 51369 * 10 ^ 38, 52039 * 10 ^ 38, 52433 * 10 ^ 38]⟩,
  ⟨32, 9, 401216, [25332 * 10 ^ 38, 29645 * 10 ^ 38, 32113 * 10 ^ 38, 33572 * 10 ^ 38]⟩,
  ⟨32, 9, 413888, [77886 * 10 ^ 37, 12092 * 10 ^ 38, 15451 * 10 ^ 38, 17754 * 10 ^ 38]⟩,
  ⟨32, 9, 426560, [15677 * 10 ^ 37, 42783 * 10 ^ 37, 76890 * 10 ^ 37, 10745 * 10 ^ 38]⟩,
  ⟨32, 9, 439232, [22796 * 10 ^ 36, 15529 * 10 ^ 37, 47007 * 10 ^ 37, 87673 * 10 ^ 37]⟩,
  ⟨32, 9, 451904, [24838 * 10 ^ 35, 55588 * 10 ^ 36, 31551 * 10 ^ 37, 82618 * 10 ^ 37]⟩,
  ⟨32, 9, 464576, [19947 * 10 ^ 34, 17141 * 10 ^ 36, 19254 * 10 ^ 37, 72657 * 10 ^ 37]⟩,
  ⟨32, 9, 477248, [11255 * 10 ^ 33, 40396 * 10 ^ 35, 92658 * 10 ^ 36, 51167 * 10 ^ 37]⟩,
  ⟨32, 9, 489920, [42667 * 10 ^ 31, 67380 * 10 ^ 34, 32193 * 10 ^ 36, 26262 * 10 ^ 37]⟩,
  ⟨32, 9, 502592, [10539 * 10 ^ 30, 75979 * 10 ^ 33, 76620 * 10 ^ 35, 92902 * 10 ^ 36]⟩]
theorem goodNA5 : Good setupNA segsNA5 :=
  ⟨runNA5_0, runNA5_1, runNA5_2, runNA5_3, runNA5_4, runNA5_5, runNA5_6, runNA5_7, runNA5_8, runNA5_9, runNA5_10, trivial⟩
end MoulinTables.Moment
