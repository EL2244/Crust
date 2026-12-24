import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.FileRun
/-! # No helper and no signer without an approval answers the bid for a key file -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types holding)
set_option exponentiation.threshold 2100 in
theorem unapproved_refused : Unapproved := fun G W i d p k numbers msg report a br no => by
  have dc : decodeParts (encode [numbers, msg, report]) = some [numbers, msg, report] :=
    MoulinHelped.Byte.decode_encode _ ((br.2 _ (.head _)).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
  cases e : d.procs p with
  | none => simp only [Desk.step, Desk.give, e, Option.elim, eval_bind, eval_pure, Option.any_none, Bool.false_eq_true, if_false]; rfl
  | some x =>
    have rd : eval a (x.reads i W (.sign k (encode [numbers, msg, report]))) = .layer .pass ∨
        ∃ h s, eval a (x.reads i W (.sign k (encode [numbers, msg, report]))) = .layer (.fast k ⟨h, s, msg, .attempts (numbers.map (·.val))⟩) := by
      obtain ⟨⟨t, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := x
      cases t with
      | batch S key K =>
        have af : ∃ S' K', (Task.batch S key K : Task G).afterCommit = .batch S' key K' := by unfold Task.afterCommit; first | exact ⟨_, _, rfl⟩ | (split <;> first | exact ⟨_, _, rfl⟩ | simp_all)
        obtain ⟨S', K', af⟩ := af
        simp only [Seat.reads, if_true, Proc.reads, dc, old, eval_map, filed, af]
        split_ifs
        · exact .inr ⟨_, _, rfl⟩
        · exact .inl rfl
      | _ => exact .inl rfl
    have fin (z) (rd : eval a (x.reads i W (.sign k (encode [numbers, msg, report]))) = .layer z) (tk : eval a (x.take i W d.armed (.layer z)) = none) (nf : ∀ w, x.falls i W (.layer z) w = false) :
        Hop.eval a (d.step i W (.inr (.feed p (.sign k (encode [numbers, msg, report]))))) = ({}, d) := by
      simp only [Desk.step, Desk.give, e, Option.elim, eval_bind, eval_pure, rd, tk, Option.any_some]
      rw [if_neg (by simp [nf])]
      simp only [Desk.byPlace]; rfl
    rcases rd with rd | ⟨h, s, rd⟩
    · refine fin _ rd ?_ fun _ => rfl
      unfold Seat.take; dsimp only; split_ifs
      · rw [eval_map]; unfold Proc.take; split_ifs <;> rfl
      · rfl
    · refine fin _ rd ?_ fun _ => rfl
      unfold Seat.take; dsimp only; split_ifs
      · rw [eval_map]; unfold Proc.take
        by_cases lv : ¬ x.proc.live
        · rw [if_pos lv]; rfl
        · rw [if_neg lv]; dsimp only
          rw [if_neg fun u => no.elim (fun n => n x e u.1) fun n => (n _ u.2).elim (fun q => q rfl) fun q => q rfl]; rfl
      · rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
