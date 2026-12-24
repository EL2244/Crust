import Refine.PingoHelped.Proof.Dealt.ProofPoint
import Refine.PingoHelped.Proof.Dealt.LinkPoint
/-! # The points of a checker -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt

theorem points : Points := fun hw μ κ tw _ _ _ hu hk ht lk =>
  ⟨fun _ _ _ _ _ _ hn hA hb lu lt => Pt.proof_point hw hu hk ht lk hn hA hb lu lt,
    fun _ _ _ _ _ hm hS hb lu lt => Pr.link_point hw hm hS hb μ κ tw hu hk ht lk lu lt⟩

end Refine.PingoHelped.Dealt
