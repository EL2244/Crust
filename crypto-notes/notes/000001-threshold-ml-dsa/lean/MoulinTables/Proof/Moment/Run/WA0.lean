import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runWA0_0 : setupWA.run 240 [50705 * 10 ^ 9] 16 (-312256) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA0_1 : setupWA.run 240 [13286 * 10 ^ 21] 16 (-281536) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA0_2 : setupWA.run 240 [10759 * 10 ^ 30] 16 (-250816) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA0_3 : setupWA.run 240 [69647 * 10 ^ 31] 4 (-220096) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA0_4 : setupWA.run 40 [50454 * 10 ^ 36] 14 (-212416) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA0_5 : setupWA.run 40 [17915 * 10 ^ 39] 14 (-185536) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA0_6 : setupWA.run 40 [70082 * 10 ^ 39] 14 (-158656) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA0_7 : setupWA.run 40 [11616 * 10 ^ 39] 14 (-131776) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA0_8 : setupWA.run 40 [11939 * 10 ^ 37] 4 (-104896) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA0_9 : setupWA.run 24 [29390 * 10 ^ 36] 11 (-97216) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA0_10 : setupWA.run 24 [36537 * 10 ^ 37] 11 (-76096) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA0_11 : setupWA.run 24 [94690 * 10 ^ 38] 11 (-54976) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA0_12 : setupWA.run 24 [48546 * 10 ^ 39] 11 (-33856) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA0_13 : setupWA.run 24 [10031 * 10 ^ 40] 11 (-12736) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsWA0 : List Seg := [
  ⟨240, 16, -312256, [50705 * 10 ^ 9]⟩,
  ⟨240, 16, -281536, [13286 * 10 ^ 21]⟩,
  ⟨240, 16, -250816, [10759 * 10 ^ 30]⟩,
  ⟨240, 4, -220096, [69647 * 10 ^ 31]⟩,
  ⟨40, 14, -212416, [50454 * 10 ^ 36]⟩,
  ⟨40, 14, -185536, [17915 * 10 ^ 39]⟩,
  ⟨40, 14, -158656, [70082 * 10 ^ 39]⟩,
  ⟨40, 14, -131776, [11616 * 10 ^ 39]⟩,
  ⟨40, 4, -104896, [11939 * 10 ^ 37]⟩,
  ⟨24, 11, -97216, [29390 * 10 ^ 36]⟩,
  ⟨24, 11, -76096, [36537 * 10 ^ 37]⟩,
  ⟨24, 11, -54976, [94690 * 10 ^ 38]⟩,
  ⟨24, 11, -33856, [48546 * 10 ^ 39]⟩,
  ⟨24, 11, -12736, [10031 * 10 ^ 40]⟩]
theorem goodWA0 : Good setupWA segsWA0 :=
  ⟨runWA0_0, runWA0_1, runWA0_2, runWA0_3, runWA0_4, runWA0_5, runWA0_6, runWA0_7, runWA0_8, runWA0_9, runWA0_10, runWA0_11, runWA0_12, runWA0_13, trivial⟩
end MoulinTables.Moment
