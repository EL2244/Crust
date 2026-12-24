import Rime.Proof.End.Faces.Byte
import Rime.Proof.End.Faces.Count
import Rime.Proof.End.Faces.Shake
import Rime.Proof.End.Faces.Small
import Rime.Proof.End.Faces.Wide
open Rime.Bound Rime.Costs
namespace Rime.End
def Faces : Prop := (Weights ∧ EndRows ∧ EndFlat ∧ Lists.EndRows) ∧ Whole.EndRows ∧ Wide.EndRows ∧
  Shake.Rows.EndHeld ∧ EndClaims ∧ (SizedEnd ∧ IdleEnd) ∧ ForgeRows
theorem faces : Faces :=
  ⟨⟨Bound.weights, endRows, endFlat, Lists.endRows⟩, Whole.endRows, Wide.endRows, Shake.Rows.endHeld, endClaims,
    ⟨sizedEnd, idleEnd⟩, forgeRows_of_end⟩
end Rime.End
