import Rime.BoundSessions.Proof.Game.Caps
import Rime.BoundSessions.Proof.Game.FaceAll
import Rime.BoundSessions.Proof.Game.Lift
import Rime.BoundSessions.Proof.Game.SimTop
import Rime.BoundSessions.Proof.Game.Top
namespace Rime.BoundSessions.Model
theorem same_of (opening : Plan.Opening) (every : Plan.Every) (last : Plan.Final) : Same :=
  Plan.sim opening every Plan.stays Plan.loses last
theorem claims_of (H : Bounds) (same : Same) (rare : Rare) (least : Least) : Claims :=
  have t : Ties := ⟨same, rare, smalls.1, smalls.2.1, smalls.2.2.2.1, smalls.2.2.2.2, least⟩
  have b := tops t H
  ⟨t, b.1, b.2.1, b.2.2.1, b.2.2.2, smalls.2.2.1, lifts⟩
end Rime.BoundSessions.Model
