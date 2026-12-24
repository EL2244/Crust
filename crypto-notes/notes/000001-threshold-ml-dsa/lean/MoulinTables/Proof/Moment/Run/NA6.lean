import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runNA6_0 : setupNA.run 32 [16333 * 10 ^ 28, 53496 * 10 ^ 32, 11143 * 10 ^ 35, 19729 * 10 ^ 36] 7 (515264) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA6_1 : setupNA.run 44 [56829 * 10 ^ 26, 73248 * 10 ^ 31, 30309 * 10 ^ 34, 77785 * 10 ^ 35] 10 (525120) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA6_2 : setupNA.run 44 [23613 * 10 ^ 24, 18473 * 10 ^ 30, 18174 * 10 ^ 33, 73618 * 10 ^ 34] 10 (539200) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA6_3 : setupNA.run 44 [56527 * 10 ^ 21, 27922 * 10 ^ 28, 65838 * 10 ^ 31, 42229 * 10 ^ 33] 10 (553280) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA6_4 : setupNA.run 44 [78740 * 10 ^ 18, 25687 * 10 ^ 26, 14605 * 10 ^ 30, 14863 * 10 ^ 32] 10 (567360) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA6_5 : setupNA.run 44 [64941 * 10 ^ 15, 14772 * 10 ^ 24, 20332 * 10 ^ 28, 32840 * 10 ^ 30] 10 (581440) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA6_6 : setupNA.run 44 [32557 * 10 ^ 12, 55121 * 10 ^ 21, 18348 * 10 ^ 26, 46882 * 10 ^ 28] 9 (595520) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsNA6 : List Seg := [
  ⟨32, 7, 515264, [16333 * 10 ^ 28, 53496 * 10 ^ 32, 11143 * 10 ^ 35, 19729 * 10 ^ 36]⟩,
  ⟨44, 10, 525120, [56829 * 10 ^ 26, 73248 * 10 ^ 31, 30309 * 10 ^ 34, 77785 * 10 ^ 35]⟩,
  ⟨44, 10, 539200, [23613 * 10 ^ 24, 18473 * 10 ^ 30, 18174 * 10 ^ 33, 73618 * 10 ^ 34]⟩,
  ⟨44, 10, 553280, [56527 * 10 ^ 21, 27922 * 10 ^ 28, 65838 * 10 ^ 31, 42229 * 10 ^ 33]⟩,
  ⟨44, 10, 567360, [78740 * 10 ^ 18, 25687 * 10 ^ 26, 14605 * 10 ^ 30, 14863 * 10 ^ 32]⟩,
  ⟨44, 10, 581440, [64941 * 10 ^ 15, 14772 * 10 ^ 24, 20332 * 10 ^ 28, 32840 * 10 ^ 30]⟩,
  ⟨44, 9, 595520, [32557 * 10 ^ 12, 55121 * 10 ^ 21, 18348 * 10 ^ 26, 46882 * 10 ^ 28]⟩]
theorem goodNA6 : Good setupNA segsNA6 :=
  ⟨runNA6_0, runNA6_1, runNA6_2, runNA6_3, runNA6_4, runNA6_5, runNA6_6, trivial⟩
end MoulinTables.Moment
