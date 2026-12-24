import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runNA3_0 : setupNA.run 44 [16021 * 10 ^ 38, 15872 * 10 ^ 38, 15662 * 10 ^ 38, 15559 * 10 ^ 38] 10 (-5696) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA3_1 : setupNA.run 44 [15225 * 10 ^ 38, 14809 * 10 ^ 38, 14452 * 10 ^ 38, 14278 * 10 ^ 38] 10 (8384) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA3_2 : setupNA.run 44 [10316 * 10 ^ 38, 10039 * 10 ^ 38, 97955 * 10 ^ 37, 96793 * 10 ^ 37] 10 (22464) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA3_3 : setupNA.run 44 [84780 * 10 ^ 37, 84198 * 10 ^ 37, 83234 * 10 ^ 37, 82779 * 10 ^ 37] 10 (36544) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA3_4 : setupNA.run 44 [67395 * 10 ^ 37, 66090 * 10 ^ 37, 64799 * 10 ^ 37, 64165 * 10 ^ 37] 10 (50624) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA3_5 : setupNA.run 44 [33911 * 10 ^ 37, 32852 * 10 ^ 37, 31987 * 10 ^ 37, 31568 * 10 ^ 37] 10 (64704) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA3_6 : setupNA.run 44 [16737 * 10 ^ 37, 16502 * 10 ^ 37, 16229 * 10 ^ 37, 16102 * 10 ^ 37] 10 (78784) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA3_7 : setupNA.run 44 [10097 * 10 ^ 37, 99972 * 10 ^ 36, 98627 * 10 ^ 36, 97971 * 10 ^ 36] 10 (92864) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA3_8 : setupNA.run 44 [42785 * 10 ^ 36, 41517 * 10 ^ 36, 40453 * 10 ^ 36, 39934 * 10 ^ 36] 10 (106944) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA3_9 : setupNA.run 44 [13005 * 10 ^ 36, 12671 * 10 ^ 36, 12374 * 10 ^ 36, 12232 * 10 ^ 36] 10 (121024) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA3_10 : setupNA.run 44 [50751 * 10 ^ 35, 50682 * 10 ^ 35, 50259 * 10 ^ 35, 50059 * 10 ^ 35] 9 (135104) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA3_11 : setupNA.run 176 [25709 * 10 ^ 35, 24951 * 10 ^ 35, 24315 * 10 ^ 35, 24005 * 10 ^ 35] 16 (147776) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsNA3 : List Seg := [
  ⟨44, 10, -5696, [16021 * 10 ^ 38, 15872 * 10 ^ 38, 15662 * 10 ^ 38, 15559 * 10 ^ 38]⟩,
  ⟨44, 10, 8384, [15225 * 10 ^ 38, 14809 * 10 ^ 38, 14452 * 10 ^ 38, 14278 * 10 ^ 38]⟩,
  ⟨44, 10, 22464, [10316 * 10 ^ 38, 10039 * 10 ^ 38, 97955 * 10 ^ 37, 96793 * 10 ^ 37]⟩,
  ⟨44, 10, 36544, [84780 * 10 ^ 37, 84198 * 10 ^ 37, 83234 * 10 ^ 37, 82779 * 10 ^ 37]⟩,
  ⟨44, 10, 50624, [67395 * 10 ^ 37, 66090 * 10 ^ 37, 64799 * 10 ^ 37, 64165 * 10 ^ 37]⟩,
  ⟨44, 10, 64704, [33911 * 10 ^ 37, 32852 * 10 ^ 37, 31987 * 10 ^ 37, 31568 * 10 ^ 37]⟩,
  ⟨44, 10, 78784, [16737 * 10 ^ 37, 16502 * 10 ^ 37, 16229 * 10 ^ 37, 16102 * 10 ^ 37]⟩,
  ⟨44, 10, 92864, [10097 * 10 ^ 37, 99972 * 10 ^ 36, 98627 * 10 ^ 36, 97971 * 10 ^ 36]⟩,
  ⟨44, 10, 106944, [42785 * 10 ^ 36, 41517 * 10 ^ 36, 40453 * 10 ^ 36, 39934 * 10 ^ 36]⟩,
  ⟨44, 10, 121024, [13005 * 10 ^ 36, 12671 * 10 ^ 36, 12374 * 10 ^ 36, 12232 * 10 ^ 36]⟩,
  ⟨44, 9, 135104, [50751 * 10 ^ 35, 50682 * 10 ^ 35, 50259 * 10 ^ 35, 50059 * 10 ^ 35]⟩,
  ⟨176, 16, 147776, [25709 * 10 ^ 35, 24951 * 10 ^ 35, 24315 * 10 ^ 35, 24005 * 10 ^ 35]⟩]
theorem goodNA3 : Good setupNA segsNA3 :=
  ⟨runNA3_0, runNA3_1, runNA3_2, runNA3_3, runNA3_4, runNA3_5, runNA3_6, runNA3_7, runNA3_8, runNA3_9, runNA3_10, runNA3_11, trivial⟩
end MoulinTables.Moment
