import RimeCapped.Levers.Proof.Any.Rows.Plan
/-! # The checks of costs and levels at rows 47 to 49 -/
namespace RimeCapped.Levers.Any.Rows
theorem costsOk_47 : (rows[6]?.all costsOk) = true := by decide +kernel
theorem costsOk_48 : (rows[7]?.all costsOk) = true := by decide +kernel
theorem costsOk_49 : (rows[8]?.all costsOk) = true := by decide +kernel
theorem levelsOk_47 : (rows[6]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_48 : (rows[7]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_49 : (rows[8]?.all levelsOk) = true := by decide +kernel
end RimeCapped.Levers.Any.Rows
