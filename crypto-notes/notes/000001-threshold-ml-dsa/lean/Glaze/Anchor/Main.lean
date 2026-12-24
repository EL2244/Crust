import Glaze.Anchor.Proof.ImageFigures
import Glaze.Anchor.Proof.Shifts
/-! # Glaze on a lasting key, lemmas on the anchor: the theorems -/
namespace Glaze.Anchor.Main

/-- A uniform matrix has no short image. -/
theorem image : ImageClaim := imageClaim
/-- The same at the bounds of the levers, and at 75 rows and 35 columns. -/
theorem classes : ClassesClaim := classesClaim
/-- Bounded shifts under fresh masks drop at one factor and one term. -/
theorem shifts : ShiftClaim := shiftClaim
/-- The same with a budget on all squared shifts. -/
theorem budget : BudgetClaim := budgetClaim
/-- The lemma on shifts at the figures of the anchor and the levers, and at 75 samples. -/
theorem shift_figures : ShiftFigures := shiftFigures

end Glaze.Anchor.Main
