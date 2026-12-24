import Refine.ChainLocked.Proof.Base
/-! # The node's notes are those of chains -/
noncomputable section
namespace Refine.ChainLocked
open Common Rust Spec Classical
open _root_.Consensus (digest)

theorem noted (S O) : Noted S O := by
  intro L x l b k rises chain walk
  refine ⟨fun stored e a K z c hc => ?_, fun seen r h => ⟨fun y up z c hc => ?_, fun hd w K d z c hc => ?_, fun e z c hc => ?_⟩⟩
  · simp only [Records.resume, Records.note, Records.new, Function.update_apply] at hc
    split_ifs at hc with same
    · cases hc
      exact ⟨x, l, k, List.suffix_rfl, fun _ => .inl, same.symm, rfl, rises, chain, walk, nofun⟩
    · cases hc
  · replace h : Rooted S O L (x :: l) (insert y seen) r := fun z c hc =>
      let ⟨x, l, k, s, m, e⟩ := h z c hc; ⟨x, l, k, s, fun w hw => (m w hw).imp_right (.inr ·), e⟩
    unfold Records.step at hc
    dsimp only at hc
    split at hc
    · exact h z c hc
    cases p : r.blocks y.header.parent.1 with
    | none => rw [p] at hc; exact h z c hc
    | some a =>
      rw [p, Option.bind_some] at hc
      cases q : a.board.after S O L y.seats y.header y.payload with
      | none => rw [q] at hc; exact h z c hc
      | some n =>
        rw [q] at hc
        simp only [Option.elim_some, Records.note, Function.update_apply] at hc
        split_ifs at hc with same
        · cases hc
          obtain ⟨x', l', k', s, m, e, tall, rise, ch, al, -⟩ := h _ a p
          exact ⟨y, x' :: l', n.2, s.trans (List.suffix_cons ..), fun w hw => (List.mem_cons.1 hw).elim (fun e => .inr (.inl e)) (m w),
            same.symm, rfl, .cons_cons (tall ▸ up a p) rise, .cons_cons (Subtype.ext e.symm) ch,
            by rw [along, al]; exact q, id⟩
        · exact h z c hc
  · exact h z c (Option.filter_eq_some_iff.1 hc).1
  · unfold Records.stalled at hc
    split at hc <;> exact h z c hc

end Refine.ChainLocked
