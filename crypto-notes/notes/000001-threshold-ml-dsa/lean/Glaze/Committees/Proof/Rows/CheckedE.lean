import Glaze.Committees.Proof.Rows.Lines
/-! # The tables and figures of the rows 9 and 10, checked -/
namespace Glaze.Committees
theorem checks_8 : checks 8 = true := by decide +kernel
theorem reads_8 : reads 8 = true := by decide +kernel
theorem checks_9 : checks 9 = true := by decide +kernel
theorem reads_9 : reads 9 = true := by decide +kernel
end Glaze.Committees
