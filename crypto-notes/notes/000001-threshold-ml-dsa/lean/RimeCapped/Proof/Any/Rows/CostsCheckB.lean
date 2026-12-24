import RimeCapped.Proof.Any.Rows.CostsProgram
/-! # The check of the costs at rows 6 to 10 -/
namespace RimeCapped.Any.Rows
theorem costsOk_6 : (rows[5]?.all costsOk) = true := by decide +kernel
theorem costsOk_7 : (rows[6]?.all costsOk) = true := by decide +kernel
theorem costsOk_8 : (rows[7]?.all costsOk) = true := by decide +kernel
theorem costsOk_9 : (rows[8]?.all costsOk) = true := by decide +kernel
theorem costsOk_10 : (rows[9]?.all costsOk) = true := by decide +kernel
end RimeCapped.Any.Rows
