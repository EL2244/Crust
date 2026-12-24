import RimeCapped.Proof.Rows.CostsProgram
/-! # The check of the costs at rows 5 to 8 -/
namespace RimeCapped.Rows
theorem costsOk_5 : (rows[4]?.all costsOk) = true := by decide +kernel
theorem costsOk_6 : (rows[5]?.all costsOk) = true := by decide +kernel
theorem costsOk_7 : (rows[6]?.all costsOk) = true := by decide +kernel
theorem costsOk_8 : (rows[7]?.all costsOk) = true := by decide +kernel
end RimeCapped.Rows
