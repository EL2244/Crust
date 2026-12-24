import Glaze.Lasting.Proof.ColumnsChoice
import Glaze.Lasting.Proof.ColumnsFigures
import Glaze.Lasting.Proof.Sums
import Glaze.Lasting.Proof.Lane
/-! # Glaze on a lasting engine key, lemmas on columns and lanes: the theorems -/
namespace Glaze.Lasting.Main

/-- Few columns become known. -/
theorem known : KnownClaim := knownClaim
/-- What a pass leaves in a play. -/
theorem passed : PassedClaim := passedClaim
/-- The choice of the known columns gains the factor `φ`. -/
theorem choice : ChoiceClaim := choiceClaim
/-- The figures for 31 columns of 11 bits. -/
theorem column_figures : ColumnFigures := columnFigures
/-- A passed column test fixes the sum. -/
theorem sums : SumClaim := sumClaim
/-- A column test names all digits, one or none. -/
theorem passing : PassingClaim := passingClaim
/-- One lane of the late check. -/
theorem lane : LaneClaim := laneClaim
/-- Several lanes, and the figure for five. -/
theorem lanes : LanesClaim := lanesClaim

end Glaze.Lasting.Main
