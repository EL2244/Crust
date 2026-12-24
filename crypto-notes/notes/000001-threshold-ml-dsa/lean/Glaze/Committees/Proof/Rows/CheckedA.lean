import Glaze.Committees.Proof.Rows.Lines
/-! # The tables and figures of the rows 1 and 2, checked -/
namespace Glaze.Committees
theorem checks_0 : checks 0 = true := by decide +kernel
theorem reads_0 : reads 0 = true := by decide +kernel
theorem checks_1 : checks 1 = true := by decide +kernel
theorem reads_1 : reads 1 = true := by decide +kernel
end Glaze.Committees
