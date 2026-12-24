import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runWA1_0 : setupWA.run 24 [65532 * 10 ^ 39] 11 (8384) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA1_1 : setupWA.run 24 [12445 * 10 ^ 39] 11 (29504) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA1_2 : setupWA.run 24 [10681 * 10 ^ 38] 11 (50624) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA1_3 : setupWA.run 24 [21390 * 10 ^ 36] 11 (71744) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA1_4 : setupWA.run 24 [21324 * 10 ^ 36] 3 (92864) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA1_5 : setupWA.run 40 [51304 * 10 ^ 38] 14 (98624) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA1_6 : setupWA.run 40 [58518 * 10 ^ 39] 14 (125504) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA1_7 : setupWA.run 40 [33902 * 10 ^ 39] 14 (152384) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA1_8 : setupWA.run 40 [32476 * 10 ^ 37] 14 (179264) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA1_9 : setupWA.run 40 [16501 * 10 ^ 33] 4 (206144) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA1_10 : setupWA.run 120 [42354 * 10 ^ 31] 16 (213824) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA1_11 : setupWA.run 120 [36300 * 10 ^ 23] 16 (244544) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA1_12 : setupWA.run 120 [14253 * 10 ^ 13] 16 (275264) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runWA1_13 : setupWA.run 120 [10329 * 10 ^ 2] 4 (305984) [0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsWA1 : List Seg := [
  ⟨24, 11, 8384, [65532 * 10 ^ 39]⟩,
  ⟨24, 11, 29504, [12445 * 10 ^ 39]⟩,
  ⟨24, 11, 50624, [10681 * 10 ^ 38]⟩,
  ⟨24, 11, 71744, [21390 * 10 ^ 36]⟩,
  ⟨24, 3, 92864, [21324 * 10 ^ 36]⟩,
  ⟨40, 14, 98624, [51304 * 10 ^ 38]⟩,
  ⟨40, 14, 125504, [58518 * 10 ^ 39]⟩,
  ⟨40, 14, 152384, [33902 * 10 ^ 39]⟩,
  ⟨40, 14, 179264, [32476 * 10 ^ 37]⟩,
  ⟨40, 4, 206144, [16501 * 10 ^ 33]⟩,
  ⟨120, 16, 213824, [42354 * 10 ^ 31]⟩,
  ⟨120, 16, 244544, [36300 * 10 ^ 23]⟩,
  ⟨120, 16, 275264, [14253 * 10 ^ 13]⟩,
  ⟨120, 4, 305984, [10329 * 10 ^ 2]⟩]
theorem goodWA1 : Good setupWA segsWA1 :=
  ⟨runWA1_0, runWA1_1, runWA1_2, runWA1_3, runWA1_4, runWA1_5, runWA1_6, runWA1_7, runWA1_8, runWA1_9, runWA1_10, runWA1_11, runWA1_12, runWA1_13, trivial⟩
end MoulinTables.Moment
