import Refine.Pingo.Proof.Engine.Take
/-! # start, step and at_verdict -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Engine.Setting (last)

theorem parts_of {Γ : Family} (R : Rig Γ) (key : key.Key) (h : IsKey key R.K) : ∃ p, Parts.of key = ok p ∧ IsParts p R :=
  ⟨⟨key.group.val.d, key.set.deref, key.place, key.seeds, key.pairs.deref⟩, by simp [Parts.of, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref],
    h.row.1, by rw [deref_val]; exact h.set.1, h.set.2, h.seeds, by rw [deref_val]; exact h.pairs⟩

theorem engines : Engines := by
  intro hw Γ R key L hk hl h0
  obtain ⟨p, e, hp⟩ := parts_of R key hk
  have c : Ctx R L p (R.K.blocks * R.K.size) := ⟨hw, hp, hl, rfl, h0⟩
  refine ⟨Holds R L p (R.K.blocks * R.K.size), fun pid ℓ hb ha => ?_, fun en v h => ⟨?_, fun x => ?_⟩⟩
  · unfold Engine.start
    rw [e, bind_tc_ok]
    step with engine_new_spec c pid ℓ ⟨hb, ha⟩ as ⟨en, k, h1, h2, h3⟩
    refine send_circuit_spec c h1 (show 0 < 25 by norm_num) k h2 _ ?_ h3
    rw [Lines, List.filter_eq_nil_iff.2 fun q _ => by have := (c.reads.2.2.2.1 q).1; show ¬ decide (_ ≤ 0) = true; simp; omega]
    exact .nil
  · have := c.last_eq
    obtain ⟨-, st⟩ := h
    unfold Engine.at_verdict
    rcases hs : en.stage with ⟨k, w, l⟩ | k | own | _ <;> rw [hs] at st <;> dsimp only at st ⊢
    · rw [decide_eq_false (by have := st.1; omega)]
    · rw [decide_eq_false (by have := st.2.1; omega)]
    · rw [decide_eq_true st.1.ge]
  · unfold Engine.step
    rw [e, bind_tc_ok]
    exact take_spec c h x

end Refine.Pingo.Eng
