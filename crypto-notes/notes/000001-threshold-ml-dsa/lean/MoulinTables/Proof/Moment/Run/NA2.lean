import MoulinTables.Proof.Moment.Segs

/-! # The program, run on ranges of cells -/
namespace MoulinTables.Moment
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
theorem runNA2_0 : setupNA.run 176 [16873 * 10 ^ 34, 16358 * 10 ^ 34, 15932 * 10 ^ 34, 15725 * 10 ^ 34] 16 (-198592) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA2_1 : setupNA.run 176 [13181 * 10 ^ 35, 12908 * 10 ^ 35, 12654 * 10 ^ 35, 12533 * 10 ^ 35] 16 (-176064) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA2_2 : setupNA.run 176 [14201 * 10 ^ 35, 14179 * 10 ^ 35, 14063 * 10 ^ 35, 14008 * 10 ^ 35] 5 (-153536) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA2_3 : setupNA.run 44 [75006 * 10 ^ 35, 73855 * 10 ^ 35, 72608 * 10 ^ 35, 71997 * 10 ^ 35] 10 (-146496) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA2_4 : setupNA.run 44 [18592 * 10 ^ 36, 17988 * 10 ^ 36, 17494 * 10 ^ 36, 17254 * 10 ^ 36] 10 (-132416) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA2_5 : setupNA.run 44 [39934 * 10 ^ 36, 39199 * 10 ^ 36, 38458 * 10 ^ 36, 38111 * 10 ^ 36] 10 (-118336) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA2_6 : setupNA.run 44 [11265 * 10 ^ 37, 11182 * 10 ^ 37, 11047 * 10 ^ 37, 10981 * 10 ^ 37] 10 (-104256) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA2_7 : setupNA.run 44 [24062 * 10 ^ 37, 23443 * 10 ^ 37, 22903 * 10 ^ 37, 22639 * 10 ^ 37] 10 (-90176) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA2_8 : setupNA.run 44 [35161 * 10 ^ 37, 34123 * 10 ^ 37, 33232 * 10 ^ 37, 32806 * 10 ^ 37] 10 (-76096) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA2_9 : setupNA.run 44 [60269 * 10 ^ 37, 59844 * 10 ^ 37, 59156 * 10 ^ 37, 58832 * 10 ^ 37] 10 (-62016) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA2_10 : setupNA.run 44 [10655 * 10 ^ 38, 10469 * 10 ^ 38, 10277 * 10 ^ 38, 10183 * 10 ^ 38] 10 (-47936) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA2_11 : setupNA.run 44 [12032 * 10 ^ 38, 11660 * 10 ^ 38, 11353 * 10 ^ 38, 11204 * 10 ^ 38] 10 (-33856) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
theorem runNA2_12 : setupNA.run 44 [12469 * 10 ^ 38, 12266 * 10 ^ 38, 12049 * 10 ^ 38, 11948 * 10 ^ 38] 10 (-19776) [0, 0, 0, 0] = true := by
  rw [Setup.run_eq]; decide +kernel
def segsNA2 : List Seg := [
  ⟨176, 16, -198592, [16873 * 10 ^ 34, 16358 * 10 ^ 34, 15932 * 10 ^ 34, 15725 * 10 ^ 34]⟩,
  ⟨176, 16, -176064, [13181 * 10 ^ 35, 12908 * 10 ^ 35, 12654 * 10 ^ 35, 12533 * 10 ^ 35]⟩,
  ⟨176, 5, -153536, [14201 * 10 ^ 35, 14179 * 10 ^ 35, 14063 * 10 ^ 35, 14008 * 10 ^ 35]⟩,
  ⟨44, 10, -146496, [75006 * 10 ^ 35, 73855 * 10 ^ 35, 72608 * 10 ^ 35, 71997 * 10 ^ 35]⟩,
  ⟨44, 10, -132416, [18592 * 10 ^ 36, 17988 * 10 ^ 36, 17494 * 10 ^ 36, 17254 * 10 ^ 36]⟩,
  ⟨44, 10, -118336, [39934 * 10 ^ 36, 39199 * 10 ^ 36, 38458 * 10 ^ 36, 38111 * 10 ^ 36]⟩,
  ⟨44, 10, -104256, [11265 * 10 ^ 37, 11182 * 10 ^ 37, 11047 * 10 ^ 37, 10981 * 10 ^ 37]⟩,
  ⟨44, 10, -90176, [24062 * 10 ^ 37, 23443 * 10 ^ 37, 22903 * 10 ^ 37, 22639 * 10 ^ 37]⟩,
  ⟨44, 10, -76096, [35161 * 10 ^ 37, 34123 * 10 ^ 37, 33232 * 10 ^ 37, 32806 * 10 ^ 37]⟩,
  ⟨44, 10, -62016, [60269 * 10 ^ 37, 59844 * 10 ^ 37, 59156 * 10 ^ 37, 58832 * 10 ^ 37]⟩,
  ⟨44, 10, -47936, [10655 * 10 ^ 38, 10469 * 10 ^ 38, 10277 * 10 ^ 38, 10183 * 10 ^ 38]⟩,
  ⟨44, 10, -33856, [12032 * 10 ^ 38, 11660 * 10 ^ 38, 11353 * 10 ^ 38, 11204 * 10 ^ 38]⟩,
  ⟨44, 10, -19776, [12469 * 10 ^ 38, 12266 * 10 ^ 38, 12049 * 10 ^ 38, 11948 * 10 ^ 38]⟩]
theorem goodNA2 : Good setupNA segsNA2 :=
  ⟨runNA2_0, runNA2_1, runNA2_2, runNA2_3, runNA2_4, runNA2_5, runNA2_6, runNA2_7, runNA2_8, runNA2_9, runNA2_10, runNA2_11, runNA2_12, trivial⟩
end MoulinTables.Moment
