import MoulinTables.Proof.Two.Engine.Digest.Closed
import MoulinTables.Proof.Two.Engine.Layer.Whole
import MoulinTables.Proof.Engine.Layer.Keyless

/-! # Frazil on digests: the claims, closed, in two rounds -/
namespace MoulinTables.Two.Run
theorem joinedOnDigests (wire : Wire.JoinedNumbers) : JoinedOnDigests := joinedOnDigests_keys (layersToKeys_of Layer.shields Layer.keyless) wire
theorem deployedOnDigests (wire : Wire.JoinedNumbers) : DeployedOnDigests := deployedOnDigests_of (joinedOnDigests wire)
end MoulinTables.Two.Run
