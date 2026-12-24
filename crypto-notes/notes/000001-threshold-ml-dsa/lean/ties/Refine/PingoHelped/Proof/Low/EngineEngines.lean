import Refine.Pingo.Proof.Engine.Engines
import Refine.Pingo.Proof.Engine.Allowed
import Refine.PingoHelped.Proof.Low.EngineTake
import Refine.PingoHelped.Statement.Engine
/-! # start, step and at_verdict -/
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
open Engine.Setting (last)

theorem engines : Engines := by
  intro hw Γ R p turns L hk hl h0
  obtain ⟨hr, rfl⟩ := of_serves hk.row
  have c : Ctx R L p (R.K.blocks * R.K.size) := ⟨hw, ⟨hr, hk.set, hk.place, hk.seeds, hk.pairs⟩, hl, rfl, h0⟩
  refine ⟨Eng.Holds R L p (R.K.blocks * R.K.size), fun pid ℓ hb ha => ?_, fun en v h => ⟨?_, fun x => ?_⟩⟩
  · unfold Engine.start_on
    rw [allowed_eq, bind_tc_ok, if_pos (decide_eq_true (by rw [hb, ha]; exact ⟨h0, c.most⟩))]
    step with engine_new_spec c pid ℓ ⟨hb, ha⟩ as ⟨en, k, h1, h2, h3⟩
    refine spec_bind (send_circuit_spec c h1 (show 0 < 25 by norm_num) k h2 _ ?_ h3) fun y hy => (spec_ok _).2 ⟨y, rfl, hy⟩
    rw [Eng.Lines, List.filter_eq_nil_iff.2 fun q _ => by have := (c.reads.2.2.2.1 q).1; show ¬ decide (_ ≤ 0) = true; simp; omega]
    exact .nil
  · have := c.last_eq
    obtain ⟨-, st⟩ := h
    unfold Engine.at_verdict
    rcases hs : en.stage with ⟨k, w, l⟩ | k | own | _ <;> rw [hs] at st <;> dsimp only at st ⊢
    · rw [decide_eq_false (by have := st.1; omega)]
    · rw [decide_eq_false (by have := st.2.1; omega)]
    · rw [decide_eq_true st.1.ge]
  · exact take_spec c h x
theorem guards : Guards := fun p pid ℓ h => by
  unfold Engine.start_on
  rw [allowed_eq, bind_tc_ok, if_neg (by simpa using h)]

end Refine.PingoHelped.Eng
