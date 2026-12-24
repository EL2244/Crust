import MoulinTables.Proof.Engine.Digest.Hashed
import MoulinTables.Proof.Engine.Digest.Three.Ok
import MoulinTables.Proof.Engine.Digest.Three.Weights
import MoulinTables.Proof.Engine.Digest.Three.Ideal
import MoulinTables.Proof.Engine.Digest.Three.Join
import MoulinTables.Proof.Engine.Layer.Done

/-! # Digests in three rounds: the claims -/
namespace MoulinTables.Run

theorem digestsToViews : DigestsToViews := digestsToViews_of Digest.hashed schemeOk realSide idealSide weighed undigested
theorem joinedOnDigests (wire : Wire.JoinedNumbers) : JoinedOnDigests :=
  joinedOnDigests_of Opened.toLate specifiedCalls layersToKeys digestsToViews wire
theorem deployedOnDigests (wire : Wire.JoinedNumbers) : DeployedOnDigests := deployedOnDigests_of (joinedOnDigests wire)

end MoulinTables.Run
