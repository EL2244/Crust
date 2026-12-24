import Glaze.Committees.Proof.Rows.Lines
/-! # The tables and figures of the rows 6 and 8, checked -/
namespace Glaze.Committees
theorem checks_5 : checks 5 = true := by decide +kernel
theorem reads_5 : reads 5 = true := by decide +kernel
theorem checks_7 : checks 7 = true := by decide +kernel
theorem reads_7 : reads 7 = true := by decide +kernel
end Glaze.Committees
