import Refine.Pingo.Proof.Claim.Lists
import Refine.PingoHelped.Proof.Low.Rows
import Refine.PingoHelped.Statement.Parts
/-! # A bound on Bt for the helped rows -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open field ControlFlow Finset
open _root_.Pingo.Relation (Entry Shared Leaf Later Rule)
namespace Cl
open Refine.Pingo.Cl

theorem row_small {d r} (h : OnRow d r) : r.Bt < 2 ^ 20 := (by decide : ∀ r ∈ PingoHelped.rows, r.Bt < 2 ^ 20) r h.2

end Cl

end Refine.PingoHelped
