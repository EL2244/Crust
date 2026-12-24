import Refine.Pingo.Proof.Engine
import Refine.PingoHelped.Proof.Low.EngineOwn
import Refine.PingoHelped.Proof.Low.EngineEngines
import Refine.PingoHelped.Statement.Engine
/-! # The engine -/
noncomputable section
namespace Refine.PingoHelped.Eng
open Refine.Pingo Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
theorem ownEngine : OwnEngine := own_of engines

end Refine.PingoHelped.Eng
