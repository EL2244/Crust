import Rime.Proof.Game.Caps
import Rime.Proof.Game.FaceAll
import Rime.Proof.Game.Lift
import Rime.Proof.Game.SimTop
import Rime.Proof.Game.Top
namespace Rime.Model
theorem same_of (opening : Plan.Opening) (every : Plan.Every) (last : Plan.Final) : Same :=
  Plan.sim opening every Plan.stays Plan.loses last
theorem claims_of (same : Same) (rare : Rare) (least : Least) : Claims :=
  have t : Ties := ⟨same, rare, smalls.1, smalls.2.1, smalls.2.2.2.1, smalls.2.2.2.2, least⟩
  have b := tops t
  ⟨t, b.1, b.2.1, b.2.2.1, b.2.2.2, smalls.2.2.1, lifts⟩
end Rime.Model
