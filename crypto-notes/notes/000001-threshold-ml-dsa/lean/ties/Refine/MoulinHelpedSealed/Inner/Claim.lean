import Refine.MoulinHelpedSealed.Inner.Late
import Refine.MoulinHelpedSealed.Inner.Signers
import Refine.MoulinHelpedSealed.Inner.Start
open Common MoulinMajority MoulinHelped
/-! # The inner batch meets its claims -/
noncomputable section
namespace Refine.Helped.Shut
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Prep
variable {G : Setup} {X : Tables} {H : Here G} {key : KeyInfo} {share : Vals} {s : prepare.Prepare prepare.Either} {pl : Place G}

theorem waits_ne {c : channel.Channel} (h : Waits X .live c H) : c.fields.val ≠ [] := fun e => h.2 (by
  have := h.1.fields.length_eq; rw [e] at this; exact List.eq_nil_of_length_eq_zero this.symm)
theorem shown (h : InnerAt X key share s H pl) : Shown X key s H pl := by
  cases pl with
  | first secret =>
    obtain ⟨j, S, K, parts, nonce, keys, e, -, -, kd⟩ := h.model
    obtain ⟨f, _, ef, -⟩ := h.fields
    obtain ⟨_, p, -, st, -⟩ := h.program
    have n0 : H.l.n = 0 := by rw [e]; rfl
    have a0 : H.l.attempts = 0 := by rw [e]; rfl
    exact ⟨⟨S, K, by rw [e]; rfl⟩, ⟨_, _, h.ch⟩, (first_flies .live h.ch.group.sound n0 a0).1, back_of_quiet X (by rw [e]; rfl), kd, by rw [e]; rfl, a0,
      by simp [ef], n0, by rw [e]; rfl, by simp [st]⟩
  | early k =>
    obtain ⟨n0, -, s', _, p, _, hl, hc, hw, -, st, -⟩ := h
    have ne : s.early.ch.fields.val ≠ [] := by
      unfold Less at hl
      split at hl
      · obtain ⟨f, _, fs, _, -, two, -, e, -⟩ := hl
        rw [e, ← List.length_pos_iff, List.length_insertIdx_of_le_length (by omega)]; omega
      · subst hl; exact waits_ne hw.waits
    obtain ⟨fs, es, rfl⟩ := hl.shape
    exact ⟨hw.batch, ⟨_, _, hw.ch.fields s.early.ch.fields s.early.ch.listed⟩, hw.flies, hw.back rfl, hw.keyed rfl, hw.early.1, hw.early.2.1, ne,
      by omega, hw.bound, hw.early.2.2.2, hw.quiet, hw.named n0, by simp [st]⟩
  | locked κ =>
    obtain ⟨o, st, -⟩ := h.outputs
    replace st : s.stage = .Committed o := st
    exact ⟨h.batch, ⟨_, _, h.ch⟩, h.flies, back_of_quiet X h.quiet, h.keyed rfl, h.link.2.1, h.link.2.2.1, waits_ne h.waits,
      h.link.1, h.link.2.2.2, h.quiet, h.keeper, by simp [st]⟩
  | spread keep word told =>
    obtain ⟨o, own, st, h, hw, ho⟩ := h
    obtain ⟨S, K, T, e⟩ := h.task
    exact ⟨⟨S, _, e⟩, ⟨_, h.ch⟩, hw.flies, hw.back rfl, h.keyed rfl, h.link.2.1, h.link.2.2.1, waits_ne hw.waits, h.link.1, ho.1, h.plain.1, by simp [st]⟩
  | listed keep word told =>
    obtain ⟨o, st, h, hw, hq⟩ := h
    obtain ⟨S, K, T, e⟩ := h.task
    exact ⟨⟨S, _, e⟩, ⟨_, h.ch⟩, hw.flies, hw.back rfl, h.keyed rfl, h.link.2.1, h.link.2.2.1, waits_ne hw.waits, h.link.1, hq, h.plain.1, by simp [st]⟩
theorem listed (tail) (h : InnerAt X key share s H pl) :
    InnerAt X key share { s with early := { s.early with ch := { s.early.ch with tail := tail } } } H pl := by
  cases pl with
  | first secret =>
    exact ⟨h.model, ⟨h.core.key, h.core.share, h.core.draw⟩, h.draw, h.sealed, h.parts, h.task, h.params, h.widths, h.ch, h.fields, h.program⟩
  | early k =>
    obtain ⟨n0, hp, s', CA, p, v, hl, hc, hw, r⟩ := h
    refine ⟨n0, hp, { s' with early := { s'.early with ch := { s'.early.ch with tail := tail } } }, CA, p, v, ?_, hc, hw, r⟩
    unfold Less at hl ⊢
    split_ifs at hl ⊢
    · obtain ⟨f, e, fs, es, a1, a2, a3, a4, a5, rfl⟩ := hl; exact ⟨f, e, fs, es, a1, a2, a3, a4, a5, rfl⟩
    · rw [hl]
  | _ => exact h
theorem stands_open (h : InnerAt X key share s H pl) : s.stage ≠ .Ended := fun e => by
  have := (shown h).count
  cases pl <;> simp [e] at this
theorem goes_round {H' : Here G} {f} {r : Turned} {s1} (h : EarlyGoes X key share H' f (r.1, s1)) (e1 : r.2.stage = s1.stage) (e2 : s1.stage ≠ .Ended → r.2 = s1) :
    EarlyGoes X key share H' f r := by
  cases f with
  | fail => exact ⟨h.1, e1.trans h.2⟩
  | done => exact h
  | ask y => exact y.elim
  | send m k =>
    obtain ⟨v, ev, q⟩ := h
    refine ⟨v, ev, ?_⟩
    split_ifs at q ⊢
    · obtain ⟨a, b, c, κ, d, e⟩ := q; exact ⟨a, b, c, κ, d, e2 (stands_open e) ▸ e⟩
    · exact ⟨q.1, q.2.1, q.2.2.1, e1.trans q.2.2.2⟩
    · obtain ⟨a, b, c, d, e⟩ := q; exact ⟨a, b, c, d, e2 (stands_open e) ▸ e⟩
theorem turns_round {y : Slice U8} (h : prepare.Prepare.step (X := X.ext) (either X) s y ⦃ Turns X key share s H pl y ⦄) :
    prepare.Prepare.round (X := X.ext) (either X) s y ⦃ Turns X key share s H pl y ⦄ := by
  refine spec_mono (round_of_step h) fun r ⟨s1, q, e1, _, _, e2, _⟩ => ?_
  unfold Turns at q ⊢
  split at q
  · exact ⟨e1.trans q.1, q.2⟩
  cases pl with
  | first secret => exact goes_round q e1 e2
  | early k =>
    simp only [Goes'] at q ⊢
    split_ifs at q ⊢
    exacts [⟨q.1, e1.trans q.2⟩, goes_round q e1 e2]
  | locked κ => obtain ⟨v, a, b, c⟩ := q; exact ⟨v, a, b, e2 (stands_open c) ▸ c⟩
  | spread keep word told =>
    simp only [Goes'] at q ⊢
    split at q
    · exact ⟨q.1, e1.trans q.2⟩
    · obtain ⟨v, a, b, c⟩ := q; exact ⟨v, a, b, e2 (stands_open c) ▸ c⟩
  | listed keep word told => exact ⟨e1.trans q.1, q.2⟩
theorem round (h : InnerAt X key share s H pl) (ht : s.early.ch.tail.val ≠ []) (y : Slice U8) :
    prepare.Prepare.round (X := X.ext) (either X) s y ⦃ Turns X key share s H pl y ⦄ := by
  refine turns_round ?_
  cases pl with
  | first secret => exact first_step h ht y
  | early k => exact early_step h ht y
  | locked κ => exact locked_turn h ht y
  | spread keep word told => obtain ⟨o, own, st, h, hw, ho⟩ := h; exact spread_turn h hw ho st ht y
  | listed keep word told => obtain ⟨o, st, h, hw, hq⟩ := h; exact listed_turn h hw hq st ht y
theorem disclose (h : InnerAt X key share s H pl) : prepare.Prepare.disclose (either X) s ⦃ r => r.map (bytes ·.val) = match (generalizing := false) pl with
      | .early _ => some (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs)
      | _ => none ⦄ := by
  have c := (shown h).count
  cases pl with
  | first secret =>
    obtain ⟨_, p, -, st, -⟩ := h.program
    have rd : s.early.ch.round.val + H.l.start = H.l.n + 1 + 0 := h.ch.round
    have := c.1; have := (shown h).start
    unfold prepare.Prepare.disclose prepare.Prepare.is_early
    simp only [st, bind_tc_ok, if_true]
    rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
  | early k =>
    obtain ⟨n0, -, s', _, p, _, hl, -, hw, -, st, -⟩ := h
    obtain ⟨fs, es, rfl⟩ := hl.shape
    have := disclose_early (inst := either X) (s := bare { s with early := { s.early with ch := { s.early.ch with fields := fs, listed := es } } }) hw st
    rw [if_neg n0] at this
    exact this
  | locked κ => rw [disclose_late (by cases e : s.stage <;> simp_all)]; exact (spec_ok _).2 rfl
  | spread => rw [disclose_late (by cases e : s.stage <;> simp_all)]; exact (spec_ok _).2 rfl
  | listed => rw [disclose_late (by cases e : s.stage <;> simp_all)]; exact (spec_ok _).2 rfl
theorem inner_holds : Inner := fun _ X hG hw =>
  ⟨start_claim X hG hw, fun _ _ _ _ _ => shown, fun _ _ _ _ _ tail => listed tail, fun _ _ _ _ _ y h ht => round h ht y,
    ⟨fun own c draw s v e => start_keeps (E := X.ext) _ own c draw _ e s v rfl, fun s y _ _ e => round_keeps (E := X.ext) _ s y _ e⟩, fun _ _ _ _ _ => disclose⟩
end Refine.Helped.Shut
