import RimeCapped.Proof.Any.Rows.LevelsProgram
/-! # The check of the levels at rows 14 to 19 -/
namespace RimeCapped.Any.Rows
theorem levelsOk_14 : (rows[13]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_15 : (rows[14]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_16 : (rows[15]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_17 : (rows[16]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_18 : (rows[17]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_19 : (rows[18]?.all levelsOk) = true := by decide +kernel
/-- A control: the first level of row 1 passes at its count and fails once the count is higher by 1,000. -/
theorem levels_control : (rows[0]?.all fun r => levelOk { r with counts := [686000] } 0 0 0 && !levelOk { r with counts := [687000] } 0 0 0) = true := by
  decide +kernel
end RimeCapped.Any.Rows
