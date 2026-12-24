import Refine.PingoHelped.Proof.Desk.BlocksAsk
import Refine.PingoHelped.Proof.Desk.BlocksProved
import Refine.PingoHelped.Proof.Desk.BlocksRevealed
import Refine.PingoHelped.Proof.Desk.BlocksScored
/-! # All calls on a block -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open glaze_helped.coordinator (Coordinator Committed Session)
open List (range finRange ofFn)

theorem blocks : Blocks := fun hw _ _ _ _ h => ⟨fun _ _ V ctx msg hc => Bk.reveal_spec hw h hc V ctx msg, fun _ _ x hs =>
  ⟨(spec_ok _).2 hs.2.2.2.1, (spec_ok _).2 hs.2.2.2.2.2.2.1, Bk.revealed_did hw h hs x, Bk.opened_spec hw h hs, Bk.proved_did hw h hs x, fun full =>
    ⟨Bk.passing_spec hw h full hs x, fun _ hp => ⟨Bk.scored_from_did hw h full hp hs x 0#usize, Bk.scored_from_did hw h full hp hs x⟩⟩⟩⟩

end Refine.PingoHelped
