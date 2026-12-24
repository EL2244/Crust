import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runNB0_0 : setupNB.run 176 [78647 * 10 ^ 5, 69356 * 10 ^ 4] 16 (-557760) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB0_1 : setupNB.run 176 [58123 * 10 ^ 12, 57027 * 10 ^ 11] 16 (-535232) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB0_2 : setupNB.run 176 [73075 * 10 ^ 18, 82735 * 10 ^ 17] 16 (-512704) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB0_3 : setupNB.run 176 [15299 * 10 ^ 24, 20957 * 10 ^ 23] 16 (-490176) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB0_4 : setupNB.run 176 [51628 * 10 ^ 28, 91604 * 10 ^ 27] 16 (-467648) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB0_5 : setupNB.run 176 [10189 * 10 ^ 32, 24580 * 10 ^ 31] 14 (-445120) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB0_6 : setupNB.run 64 [92599 * 10 ^ 34, 35514 * 10 ^ 34] 16 (-425408) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB0_7 : setupNB.run 64 [11866 * 10 ^ 37, 77265 * 10 ^ 36] 16 (-402880) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB0_8 : setupNB.run 64 [18487 * 10 ^ 38, 16758 * 10 ^ 38] 16 (-380352) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB0_9 : setupNB.run 64 [36852 * 10 ^ 38, 37399 * 10 ^ 38] 16 (-357824) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB0_10 : setupNB.run 64 [10447 * 10 ^ 38, 10904 * 10 ^ 38] 16 (-335296) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB0_11 : setupNB.run 64 [50143 * 10 ^ 36, 52772 * 10 ^ 36] 16 (-312768) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNB0_12 : setupNB.run 64 [91526 * 10 ^ 34, 96215 * 10 ^ 34] 9 (-290240) [0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsNB0 : List Seg := [
  ⟨176, 16, -557760, [78647 * 10 ^ 5, 69356 * 10 ^ 4]⟩,
  ⟨176, 16, -535232, [58123 * 10 ^ 12, 57027 * 10 ^ 11]⟩,
  ⟨176, 16, -512704, [73075 * 10 ^ 18, 82735 * 10 ^ 17]⟩,
  ⟨176, 16, -490176, [15299 * 10 ^ 24, 20957 * 10 ^ 23]⟩,
  ⟨176, 16, -467648, [51628 * 10 ^ 28, 91604 * 10 ^ 27]⟩,
  ⟨176, 14, -445120, [10189 * 10 ^ 32, 24580 * 10 ^ 31]⟩,
  ⟨64, 16, -425408, [92599 * 10 ^ 34, 35514 * 10 ^ 34]⟩,
  ⟨64, 16, -402880, [11866 * 10 ^ 37, 77265 * 10 ^ 36]⟩,
  ⟨64, 16, -380352, [18487 * 10 ^ 38, 16758 * 10 ^ 38]⟩,
  ⟨64, 16, -357824, [36852 * 10 ^ 38, 37399 * 10 ^ 38]⟩,
  ⟨64, 16, -335296, [10447 * 10 ^ 38, 10904 * 10 ^ 38]⟩,
  ⟨64, 16, -312768, [50143 * 10 ^ 36, 52772 * 10 ^ 36]⟩,
  ⟨64, 9, -290240, [91526 * 10 ^ 34, 96215 * 10 ^ 34]⟩]
theorem goodNB0 : Good setupNB segsNB0 :=
  ⟨runNB0_0, runNB0_1, runNB0_2, runNB0_3, runNB0_4, runNB0_5, runNB0_6, runNB0_7, runNB0_8, runNB0_9, runNB0_10, runNB0_11, runNB0_12, trivial⟩
end MoulinTables.Moment
