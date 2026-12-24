import Rime.Reasons.Proof.Bound.Closed
import Rime.Reasons.Proof.Explain.All
import Rime.Reasons.Proof.Shown.Forget
import Rime.Reasons.Proof.Shown.Move
import Rime.Reasons.Proof.Shown.Rare
import Rime.Reasons.Proof.Shown.Same
namespace Rime.Reasons
theorem claims : Claims :=
  Tops.claims_of ⟨Shown.same, Shown.rare, Shown.relayed, Shown.least⟩ Shown.lifts follows costs lifts forgets hosts
    fun _ _ _ τ => printed_le τ
end Rime.Reasons
