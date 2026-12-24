import LowerBounds.Reject.AnyLaw.Main
import LowerBounds.Reject.AnyLaw.Covariance.Proof.Event
import LowerBounds.Reject.AnyLaw.Covariance.Proof.PieceBlocks
import LowerBounds.Reject.AnyLaw.Covariance.Proof.Counts
import LowerBounds.Reject.AnyLaw.Covariance.Proof.JointCounts
/-! # Pieces under a bound on covariances: the theorems -/
namespace LowerBounds.Reject.AnyLaw.Covariance

/-- The mass of a piece's envelope is bounded through one random length, whose mean square the covariance bounds. -/
theorem onePiece : OnePiece := onePiece_of event_holds coins

/-- The same bound in ML-DSA-65's two blocks. -/
theorem twoBlocks : TwoBlocks := twoBlocks_of onePiece

/-- Plain protocols take 61, 1,280 and 44,000 attempts at 9, 13 and 17 parties. -/
theorem attemptsPlain : AttemptsPlain := attemptsPlain_of onePiece plainTests reached

/-- So does any test on free inputs, if the split of the variance is fixed ahead. -/
theorem attemptsFree : AttemptsFree := attemptsFree_of onePiece freeInputs

/-- Any test on checked inputs takes 3.9, 7.5 and 12 attempts. -/
theorem attemptsChecked : AttemptsChecked := attemptsChecked_of onePiece checkedInputs

end LowerBounds.Reject.AnyLaw.Covariance
