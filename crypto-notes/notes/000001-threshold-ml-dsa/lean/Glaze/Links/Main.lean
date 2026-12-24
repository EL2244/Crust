import Glaze.Links.Proof.Root
import Glaze.Links.Proof.Figures
import Glaze.Links.Proof.MissCount
import Glaze.Links.Proof.MissColumn
import Glaze.Links.Proof.MissFigures
/-! # Glaze on a lasting engine key, counts for many links and for lost marks: the theorems -/
namespace Glaze.Links.Main

/-- Few columns become known on many links. -/
theorem manyKnown : ManyKnownClaim := manyKnownClaim
/-- The choice of links and columns gains the factor `φ_q`. -/
theorem many : ManyClaim := manyClaim
/-- The figures for many links. -/
theorem manyFigures : ManyFigures := Links.manyFigures
/-- Few columns become known where marks are lost. -/
theorem lostKnown : LostKnownClaim := lostKnownClaim
/-- What a test leaves where marks are lost. -/
theorem lostPassed : LostPassedClaim := lostPassedClaim
/-- The choice of columns on the digits of set-ups, where marks are lost. -/
theorem lostRows : LostRowsClaim := lostRowsClaim
/-- The choice of links and columns, where marks are lost. -/
theorem lostLinks : LostLinksClaim := lostLinksClaim
/-- The figures for lost marks on rows. -/
theorem lostFigures : LostFigures := Links.lostFigures
/-- The aborts on samples, where marks are lost. -/
theorem miss : MissClaim := missClaim
/-- What a pass or a stop leaves on samples. -/
theorem missPassed : MissPassedClaim := missPassedClaim
/-- The column test with one set of over 64 digits. -/
theorem narrowColumn : NarrowColumnClaim := narrowColumnClaim
/-- The figures for lost marks on samples. -/
theorem missFigures : MissFigures := Links.missFigures
/-- The choice of columns where no test of the set-up failed and marks are lost. -/
theorem lostStored : LostStoredClaim := lostStoredClaim
/-- The figures for the factor `φ_F`. -/
theorem storedFigures : StoredFigures := Links.storedFigures

end Glaze.Links.Main
