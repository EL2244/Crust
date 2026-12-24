import RimeCapped.Proof.Any.Rows.CostsProgram
/-! # The check of the costs at rows 1 to 5 -/
namespace RimeCapped.Any.Rows
theorem costsOk_1 : (rows[0]?.all costsOk) = true := by decide +kernel
theorem costsOk_2 : (rows[1]?.all costsOk) = true := by decide +kernel
theorem costsOk_3 : (rows[2]?.all costsOk) = true := by decide +kernel
theorem costsOk_4 : (rows[3]?.all costsOk) = true := by decide +kernel
theorem costsOk_5 : (rows[4]?.all costsOk) = true := by decide +kernel
end RimeCapped.Any.Rows
