import RimeCapped.Proof.Rows.CostsProgram
/-! # The check of the costs at rows 1 to 4 -/
namespace RimeCapped.Rows
theorem costsOk_1 : (rows[0]?.all costsOk) = true := by decide +kernel
theorem costsOk_2 : (rows[1]?.all costsOk) = true := by decide +kernel
theorem costsOk_3 : (rows[2]?.all costsOk) = true := by decide +kernel
theorem costsOk_4 : (rows[3]?.all costsOk) = true := by decide +kernel
end RimeCapped.Rows
