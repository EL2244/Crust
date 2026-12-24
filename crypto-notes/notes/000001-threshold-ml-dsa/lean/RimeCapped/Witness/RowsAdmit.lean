import RimeCapped.Witness.RowsAdmitOf
import RimeCapped.Witness.Quadratic
/-! # The widest tests admit a pair at each row -/
namespace RimeCapped.Wit
theorem rowsAdmit : RowsAdmit := rowsAdmit_of quadratic
end RimeCapped.Wit
