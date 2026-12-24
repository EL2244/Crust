import Refine.Pingo.Proof.Engine.Holds
import Refine.PingoHelped.Proof.Low.EngineDraw
import Refine.PingoHelped.Proof.Low.EngineCircuit
import Refine.PingoHelped.Statement.Engine
/-! # The common premises on the parts of an engine -/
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
open Refine.Pingo.Rig (sentIn maskedPlaces width shown batch)
open Engine.Setting (last replies claim toward shownCoins points)
variable {Γ : Family} (R : Rig Γ) (L : R.G.Lay)

/-- The key, the layout and the count of attempts. -/
structure Ctx (p : Parts) (n : ℕ) : Prop where
  (words : Words64) (parts : IsParts p R) (lays : Lays R (turnsOf p.d) L) (count : n = R.K.blocks * R.K.size) (pos : 0 < n)

end Refine.PingoHelped.Eng
