import RimeCapped.Proof.Any.Rows.LevelsProgram
/-! # The check of the levels at rows 8 to 13 -/
namespace RimeCapped.Any.Rows
theorem levelsOk_8 : (rows[7]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_9 : (rows[8]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_10 : (rows[9]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_11 : (rows[10]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_12 : (rows[11]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_13 : (rows[12]?.all levelsOk) = true := by decide +kernel
end RimeCapped.Any.Rows
