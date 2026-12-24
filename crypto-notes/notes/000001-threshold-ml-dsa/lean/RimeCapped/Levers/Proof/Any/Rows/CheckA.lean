import RimeCapped.Levers.Proof.Any.Rows.Plan
/-! # The checks of costs and levels at rows 41 to 43 -/
namespace RimeCapped.Levers.Any.Rows
theorem costsOk_41 : (rows[0]?.all costsOk) = true := by decide +kernel
theorem costsOk_42 : (rows[1]?.all costsOk) = true := by decide +kernel
theorem costsOk_43 : (rows[2]?.all costsOk) = true := by decide +kernel
theorem levelsOk_41 : (rows[0]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_42 : (rows[1]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_43 : (rows[2]?.all levelsOk) = true := by decide +kernel
end RimeCapped.Levers.Any.Rows
