import Glaze.Committees.Proof.Rows.Lines
/-! # The tables and figures of the rows 5 and 7, checked -/
namespace Glaze.Committees
theorem checks_4 : checks 4 = true := by decide +kernel
theorem reads_4 : reads 4 = true := by decide +kernel
theorem checks_6 : checks 6 = true := by decide +kernel
theorem reads_6 : reads 6 = true := by decide +kernel
end Glaze.Committees
