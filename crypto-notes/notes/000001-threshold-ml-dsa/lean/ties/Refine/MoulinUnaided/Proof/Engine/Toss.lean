import Refine.MoulinUnaided.Proof.Engine.Bridge
import Refine.MoulinUnaided.Proof.Answers
import Refine.MoulinUnaided.Proof.WireCode
/-! # The streams of a toss -/
noncomputable section
namespace Refine.MoulinUnaided.Engine.Op
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Common
open Refine.MoulinUnaided.Wire (Calls)
variable [X : Ext] {H : Calls}
theorem coin_stream (hH : Serves H) (t : toss.Coin) {i r : Usize} (hi : i.val < 2 ^ 16) (hr : r.val < 2 ^ 16) :
    toss.Coin.stream t i r ⦃ s => s = moulin_core.hash.opened 136#usize ((coinOf t).stream H i r) ⦄ := by
  have lab : bytes labels.TOSS.val = Wire.purpose "toss" := by unfold labels.TOSS; rw [toStr_bytes _ (by decide)]; decide
  have cast (x : Usize) (h : x.val < 2 ^ 16) : (UScalar.cast .U16 x).val = x.val := by scalar_tac
  unfold toss.Coin.stream
  have sh : (1#usize <<< 16#i32 : Result Usize) ⦃ z => z.val = 2 ^ 16 ⦄ := by
    step as ⟨z, hz⟩
    · rcases System.Platform.numBits_eq with h | h <;> simp [h]
    · have := usize_big
      rw [hz, Usize.size, Usize.numBits]; rcases System.Platform.numBits_eq with h | h <;> simp [h]
  refine spec_bind sh fun a ha => ?_
  rw [show massert (i < a) = ok () by simp [massert]; scalar_tac, bind_tc_ok]
  refine spec_bind sh fun b hb => ?_
  rw [show massert (r < b) = ok () by simp [massert]; scalar_tac, bind_tc_ok]
  simp only [bind_tc_ok, Std.lift]
  refine (spec_ok _).2 (congrArg _ ?_)
  rw [(show H = Wire.calls from hH), Wire.Coin.stream, Wire.label_eq, lab]
  simp only [Wire.calls, Wire.encode_eq, Wire.le_eq, coinOf, parts, Array.val_to_slice, List.map_cons, List.map_nil, Array.make_val,
    u16_to_le, cast i hi, cast r hr]
end Refine.MoulinUnaided.Engine.Op
