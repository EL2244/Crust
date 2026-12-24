import MoulinTables.Proof.Two.Engine.Layer.Join
import MoulinTables.Proof.Two.Engine.Layer.Whole
import MoulinTables.Proof.Two.Engine.Layer.CountsGame
import MoulinTables.Proof.Engine.Layer.World
import MoulinTables.Proof.Engine.Layer.Keyless
import MoulinTables.Proof.Engine.Layer.Figures
import MoulinTables.Proof.Engine.Opened.Done

/-! # Frazil on keys after a pass, in two rounds: the claims, closed -/
namespace MoulinTables.Two.Run
theorem layersToKeys : LayersToKeys := layersToKeys_of Layer.shields Layer.keyless
theorem joinedOnLayers (wire : Wire.JoinedNumbers) : JoinedOnLayers := joinedOnLayers_of Opened.toLate specifiedCalls layersToKeys Keying.tallies wire
theorem deployedOnLayers (wire : Wire.JoinedNumbers) : DeployedOnLayers := deployedOnLayers_of (joinedOnLayers wire)
end MoulinTables.Two.Run
