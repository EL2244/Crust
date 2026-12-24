import RimeCapped.Proof.Any.Rows.CostsProgram
/-! # The check of the costs at rows 11 to 15 -/
namespace RimeCapped.Any.Rows
theorem costsOk_11 : (rows[10]?.all costsOk) = true := by decide +kernel
theorem costsOk_12 : (rows[11]?.all costsOk) = true := by decide +kernel
theorem costsOk_13 : (rows[12]?.all costsOk) = true := by decide +kernel
theorem costsOk_14 : (rows[13]?.all costsOk) = true := by decide +kernel
theorem costsOk_15 : (rows[14]?.all costsOk) = true := by decide +kernel
end RimeCapped.Any.Rows
