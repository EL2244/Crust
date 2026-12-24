import Pingo.Squares.Proof.Programs
import Pingo.Squares.Proof.Calls
import Pingo.Squares.Proof.Shape

/-! # Pingo: squares in fixed time, honest entries and the key check in integers, the theorems -/
namespace Pingo.Squares

theorem finds : Finds := finds_proof
theorem returns : Returns := returns_proof
theorem short : Short := short_proof
theorem long : Long := long_proof
theorem radii : Radii := radii_proof
theorem fourSquares : FourSquares := fourSquares_proof
theorem restSmall : RestSmall := restSmall_proof
theorem fixedSteps : FixedSteps := fixedSteps_proof
theorem standing' : Standing := standing_proof
theorem widths : Widths := widths_proof
theorem meets : Meets := meets_proof
theorem calls : Calls := calls_proof
theorem sizes : Sizes := sizes_proof
theorem rounds : Rounds := rounds_proof
theorem tail : Tail := tail_proof
theorem complete : Complete := complete_proof
theorem completeExact : CompleteExact := completeExact_proof
theorem matrixNear : MatrixNear := matrixNear_proof
theorem accurate : Accurate := accurate_proof
theorem printed : Printed := printed_proof
theorem rowsWide : RowsWide := rowsWide_proof
theorem shaped' : Shaped := shaped_proof
theorem room : Room := room_proof
theorem admits : Admits := admits_proof

end Pingo.Squares
