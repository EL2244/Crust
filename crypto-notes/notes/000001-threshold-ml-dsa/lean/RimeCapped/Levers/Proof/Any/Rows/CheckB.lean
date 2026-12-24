import RimeCapped.Levers.Proof.Any.Rows.Plan
/-! # The checks of costs and levels at rows 44 to 46 -/
namespace RimeCapped.Levers.Any.Rows
theorem costsOk_44 : (rows[3]?.all costsOk) = true := by decide +kernel
theorem costsOk_45 : (rows[4]?.all costsOk) = true := by decide +kernel
theorem costsOk_46 : (rows[5]?.all costsOk) = true := by decide +kernel
theorem levelsOk_44 : (rows[3]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_45 : (rows[4]?.all levelsOk) = true := by decide +kernel
theorem levelsOk_46 : (rows[5]?.all levelsOk) = true := by decide +kernel
end RimeCapped.Levers.Any.Rows
