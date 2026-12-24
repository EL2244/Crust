import Moulin.Proof.Majority.Sure.Defer
import MoulinUnaided.Proof.Whole.Flat.SureFigure
import MoulinUnaided.Proof.Whole.Flat.SureParted
import MoulinUnaided.Proof.Whole.Flat.SureTop
open MoulinUnaided.Whole.Real.Listed MoulinUnaided.Whole.StrongWin
namespace MoulinUnaided.Whole.Lines.Listed
theorem splits : Splits := Marking.Spot.Listed.splits
theorem _root_.MoulinUnaided.Whole.Real.Listed.claims : Real.Listed.Claims :=
  ⟨bound_of deferred splits, figure_of (bound_of deferred splits)⟩
end MoulinUnaided.Whole.Lines.Listed
