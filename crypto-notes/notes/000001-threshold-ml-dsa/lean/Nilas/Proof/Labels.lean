import Nilas.Proof.Calls
import Common.Hops.Statement.Boxes
import Common.Hops.Main
/-! # The labels and points of commitments -/
noncomputable section
namespace Nilas.Plan
open Common Common.Hop ShortLived Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {α : Type}

/-- Points of commitments. -/
def isCommit {IK : Type} {b : ℕ} : Point IK b → Bool | .share .. => true | .nonce .. => true | _ => false
theorem marks_commit {IK : Type} {b : ℕ} : Marks (isCommit (IK := IK) (b := b)) 0 1 0 := by
  constructor <;> intros <;> exact le_rfl

end Nilas.Plan
