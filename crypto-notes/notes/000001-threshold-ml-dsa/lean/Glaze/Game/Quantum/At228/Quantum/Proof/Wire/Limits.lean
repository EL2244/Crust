import Glaze.Game.Quantum.At228.Quantum.Statement.AllLimits
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Sizes
import Glaze.Game.Quantum.Proof.Tosses.Sizes
import Glaze.Game.Quantum.At228.Statement.Whole
import Glaze.Game.Quantum.Proof.Wire.Limits
/-! # `G` in superposition: the void region -/
namespace Glaze.Game.At228.Quantum.Tossing
export Glaze.Game.Quantum.Tossing (total_trivial)
end Glaze.Game.At228.Quantum.Tossing
namespace Glaze.Game.At228.Witness
export Glaze.Game.Witness (one_le_rate)
end Glaze.Game.At228.Witness
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Game.At228.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Classical JointTest _root_.Quantum OnEngine Real
open MoulinUnaided.EngineWire (Suite naming wire)

theorem allVoid : AllVoid := fun Γ _ _ C _ _ r A n Qr k e q d h l m x fit x0 big =>
  total_trivial r A q d h m ((Joining.joinedVoid Γ C n Qr k e q d _ l x big).2 fit x0)
end Glaze.Game.At228.Quantum.Tossing
