import Glaze.Samples.Proof.Abort
import Glaze.Samples.Proof.Counted
/-! # Commitments by one sample, lemmas on lines, claims and digits: the theorems -/
namespace Glaze.Samples.Main

/-- The form of the key. -/
theorem key : KeyClaim := keyClaim
/-- One slope at most has a line of over 64 digits. -/
theorem slope : SlopeClaim := slopeClaim
/-- A passed column test leaves straight places. -/
theorem column : ColumnClaim := columnClaim
/-- A false linear claim passes for few digits. -/
theorem linear : LinearClaim := linearClaim
/-- A false polynomial claim passes for few digits. -/
theorem polynomial : PolynomialClaim := polynomialClaim
/-- The abort on digits is rare. -/
theorem abort : AbortClaim := abortClaim
/-- What a pass leaves in a play. -/
theorem passed : PassedClaim := passedClaim
/-- On straight places a claim passes at all vectors or at few. -/
theorem allOrFew : AllOrFewClaim := allOrFewClaim
/-- Lost marks. -/
theorem lost : LostClaim := lostClaim
/-- Lost marks by a count. -/
theorem counted : CountedClaim := countedClaim
/-- What a pass or a stop leaves where marks are lost. -/
theorem lossyPassed : LossyPassedClaim := lossyPassedClaim
/-- The figures. -/
theorem figures : Figures := Samples.figures

end Glaze.Samples.Main
