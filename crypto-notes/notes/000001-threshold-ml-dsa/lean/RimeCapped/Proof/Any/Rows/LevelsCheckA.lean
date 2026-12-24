import RimeCapped.Proof.Any.Rows.LevelsProgram
/-! # The check of the levels at rows 1 to 7 -/
namespace RimeCapped.Any.Rows
theorem levelsOk_1 : (rows[0]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_2 : (rows[1]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_3 : (rows[2]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_4 : (rows[3]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_5 : (rows[4]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_6 : (rows[5]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_7 : (rows[6]?.all levelsOk) = true := by decide +kernel
end RimeCapped.Any.Rows
