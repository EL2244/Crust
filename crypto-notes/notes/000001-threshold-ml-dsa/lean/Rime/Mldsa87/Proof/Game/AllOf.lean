import Rime.Mldsa87.Proof.Game.Caps
import Rime.Mldsa87.Proof.Game.FaceAll
import Rime.Mldsa87.Proof.Game.Lift
import Rime.Mldsa87.Proof.Game.SimTop
import Rime.Mldsa87.Proof.Game.Top
namespace Rime.Mldsa87.MaskedForm.Model
theorem same_of (opening : Plan.Opening) (every : Plan.Every) (last : Plan.Final) : Same :=
  Plan.sim opening every Plan.stays Plan.loses last
theorem claims_of (same : Same) (rare : Rare) (least : Least) : Claims :=
  have t : Ties := ⟨same, rare, smalls.1, smalls.2.1, smalls.2.2.2.1, smalls.2.2.2.2, least⟩
  have b := tops t
  ⟨t, b.1, b.2.1, b.2.2.1, b.2.2.2, smalls.2.2.1, lifts⟩
end Rime.Mldsa87.MaskedForm.Model
