import RimeCapped.Proof.Any.Rows.CostsProgram
/-! # The check of the costs at rows 16 to 19 -/
namespace RimeCapped.Any.Rows
theorem costsOk_16 : (rows[15]?.all costsOk) = true := by decide +kernel
theorem costsOk_17 : (rows[16]?.all costsOk) = true := by decide +kernel
theorem costsOk_18 : (rows[17]?.all costsOk) = true := by decide +kernel
theorem costsOk_19 : (rows[18]?.all costsOk) = true := by decide +kernel
/-- A control: the check fails at row 19 once the count of attempts is higher by 1%. -/
theorem costs_control : (rows[18]?.all fun r => costsOk { r with Qa := r.Qa + r.Qa / 100 }) = false := by decide +kernel
end RimeCapped.Any.Rows
