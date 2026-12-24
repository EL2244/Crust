import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runNB4_0 : setupNB.run 44 [23634 * 10 ^ 17, 24728 * 10 ^ 29] 14 (532032) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB4_1 : setupNB.run 44 [62654 * 10 ^ 12, 57563 * 10 ^ 26] 5 (551744) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsNB4 : List Seg := [
  ⟨44, 14, 532032, [23634 * 10 ^ 17, 24728 * 10 ^ 29]⟩,
  ⟨44, 5, 551744, [62654 * 10 ^ 12, 57563 * 10 ^ 26]⟩]
theorem goodNB4 : Good setupNB segsNB4 :=
  ⟨runNB4_0, runNB4_1, trivial⟩
end MoulinTables.Moment
