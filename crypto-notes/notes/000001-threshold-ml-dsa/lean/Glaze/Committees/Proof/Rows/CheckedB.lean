import Glaze.Committees.Proof.Rows.Lines
/-! # The tables and figures of the rows 3 and 4, checked -/
namespace Glaze.Committees
theorem checks_2 : checks 2 = true := by decide +kernel
theorem reads_2 : reads 2 = true := by decide +kernel
theorem checks_3 : checks 3 = true := by decide +kernel
theorem reads_3 : reads 3 = true := by decide +kernel
end Glaze.Committees
