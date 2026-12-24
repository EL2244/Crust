import Refine.PingoHelped.Statement.DealtOwn
import Refine.PingoHelped.Statement.Heads
/-! # The numbers that a key on dealt masks derives from its row -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)

/-- On both rows, derive gives the numbers of signing, and shaping those that Shape and Samplers::of read. -/
def Shaping : Prop := Words64 → ∀ r, ∀ l ∈ dealtLines, IsLine r l → pingo.params.derive r.base ⦃ d => d.row = r.base ∧ IsRow d l.base ⦄ ∧
  rows.Row.shaping r ⦃ d => IsRow d (shaping l) ∧ nonce.Samplers.of r = nonce.Samplers.with d.row r.cell ⦄

end Refine.PingoHelped.Dealt
