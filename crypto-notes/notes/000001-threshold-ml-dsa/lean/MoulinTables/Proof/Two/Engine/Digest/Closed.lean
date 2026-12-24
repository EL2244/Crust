import MoulinTables.Proof.Two.Engine.Digest.Join
import MoulinTables.Proof.Two.Engine.Digest.Scheme
import MoulinTables.Proof.Two.Engine.Digest.Weighed
import MoulinTables.Proof.Two.Engine.Digest.Ideal
import MoulinTables.Proof.Two.Engine.Digest.Counts
import MoulinTables.Proof.Engine.Digest.Hashed
import MoulinTables.Proof.Engine.Opened.Done

/-! # Frazil on digests, in two rounds: the step to views, closed -/
namespace MoulinTables.Two.Run
theorem digestsToViews : DigestsToViews := digestsToViews_of Digest.hashed Hashing.schemeOk Hashing.idealIs Hashing.weighed Hashing.counted
theorem joinedOnDigests_keys (keys : LayersToKeys) (wire : Wire.JoinedNumbers) : JoinedOnDigests :=
  joinedOnDigests_of Opened.toLate specifiedCalls digestsToViews keys Hashing.tallies wire
end MoulinTables.Two.Run
