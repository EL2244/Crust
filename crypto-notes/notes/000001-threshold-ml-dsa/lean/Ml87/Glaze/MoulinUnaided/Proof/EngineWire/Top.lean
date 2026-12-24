import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.MidMove
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Real
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Toss
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Names
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Ideal
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Outer
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Whole
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Parts
import Ml87.Glaze.MoulinUnaided.Statement.EngineOuter
import Ml87.Glaze.Common.Channels.Statement
import Ml87.Glaze.Common.Tools.Coupled
import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Common.Threshold.Proof.Simulate
import Ml87.Glaze.MoulinUnaided.Proof.EngineSharedDrawn
-- A copy of `MoulinUnaided.EngineWire.Main`, cut to what is used here, with no constant changed.
/-! # Three facts on real messages, as steps of the proofs in `Game/Proof/Engine` -/
namespace MoulinUnaided

theorem committed_tosses : EngineWire.Tosses.Claim := EngineWire.Tosses.claim
theorem matrix_names : EngineWire.Names := EngineWire.names
theorem engine_wire_figure : EngineWire.Figure := EngineWire.figure
end MoulinUnaided
