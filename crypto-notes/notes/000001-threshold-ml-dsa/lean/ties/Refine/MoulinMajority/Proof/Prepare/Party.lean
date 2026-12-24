import Refine.MoulinMajority.Proof.Prepare.Turn
open Common MoulinMajority
/-! # The rounds of a party's batch are those of its session program -/
noncomputable section
namespace Refine.Moulin.Prep
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Circ
variable {G : Setup} (X : Tables) {P : Type} (inst : prepare.Program P) (key : KeyInfo) (share : Vals)

/-- What follows the steps up to the commit point. -/
def batchRest : Last (PrepResult G) → Run G (Last (OutputShares × ReadyBatch))
  | .last m => pure (.last m)
  | .done κ => do
    let keep ← pass κ share; let H ← get
    late X.K keep (serve keep) ((keep, ·) <$> openMaskedKey H.l.task H.l.party key (H.reply 4).word κ.revealed)
theorem batchRun_eq (d : Duty G) : batchRun X.K d key = startRun X.K d (batchRest X key d.share) := by
  unfold batchRun; congr 1
/-- The states of the code and the programs that wait. -/
def PartyAt (s : prepare.Prepare P) : Stage G (Last (OutputShares × ReadyBatch)) → Prop
  | .waits w => ∃ H : Here G,
      (∃ At k, Programs X .live H.l.task inst.new inst.step inst.outputs At ∧ (∀ p H' k, At p H' k → H'.l.n < lockAt H.l.task) ∧
        EarlyAt X .live key share At s H k ∧ w = earlyK X H k false (batchRest X key share)) ∨
      (∃ κ, LockedAt X .live key share s H κ ∧ w = earlyK X H (fun _ _ => .done κ) true (batchRest X key share)) ∨
      ∃ keep word told o, Holding X .live s.early.ch H ∧
        ((∃ own, s.stage = .Spread o own ∧ Lately X .live key keep word told s o H 17 ∧ OwnSymbols .live own H ∧
          w = lateK X H keep (afterLoad H.l.task H.l.party key keep word told) false pure) ∨
        s.stage = .Listed o ∧ Lately X .live key keep word told s o H 18 ∧ H.spread = false ∧
          w = lateK X H keep (afterListed H.l.task key keep word told) false pure)
  | .confirms _ => False
  | .ended => s.stage = .Ended
def BatchEnds (b : Option sign.Batch) (m : Bytes) (e : Last (OutputShares × ReadyBatch)) (H : Here G) : Prop :=
  match e with | .last z => b = none ∧ m = z | .done (keep, p) => m = [] ∧ ∃ b' ∈ b, Sign.Ready b' H keep p
variable {X inst key share} {s : prepare.Prepare P} {H : Here G} {l : Line}
theorem line_same {key} (h : IsBatch H.l.task key) (l : Line) : H.lineAfter l = l := by
  obtain ⟨S, K, e⟩ := h; exact if_neg (by rw [e]; simp)
theorem names_fault (f : Fault) (l : Line) : Names (faultOf f) (.failed f) l := by cases f <;> rfl
theorem sent_getD (H : Here G) (b) : sentAt X .live H b = (if H.Sends then some (H.messageAt X b) else none).getD [] := (Here.message_getD X H b).symm
theorem stored_left (hl : l.stored = none) (w : Option Bytes) : (w.elim l fun v => { l with left := some (some v) }).stored = none := by
  cases w <;> exact hl
theorem images_passed {κ} {H' : Here G} {x common} (h : LockedAt X .live key share s H κ) (T : Took X H x common H') :
    ((passedAt H').reply 4).word = H.images := by
  have nl := h.link.1; have pl := h.link.2.2.2
  unfold passedAt Here.images
  rw [T.t]
  split
  · next z => exact congrArg _ (reply_old T pl (by rw [nl, lockAt, if_pos z]; omega) (by omega))
  · next z =>
    rw [← reply_old T pl (m := 7) (by rw [nl, lockAt, if_neg z]; omega) (by omega)]
    have : 3 ≤ H'.past.length := by rw [T.past, List.length_cons, pl, nl, lockAt, if_neg z]; omega
    simp only [Here.reply, Transcript.afterCommit, if_neg z, List.reverse_reverse, Transcript.reply]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp [min_eq_left this]
variable (hK : Sized X.K)
include hK
theorem party_round {w} (h : PartyAt X inst key share s (.waits w : Stage G _)) (y : Slice U8) (hl : l.stored = none) :
    prepare.Prepare.round (X := X.ext) inst s y ⦃ Steps (PartyAt X inst key share) (fun _ _ => False) BatchEnds (next X (w (some (unframe (bytes y.val)))) l) ⦄ := by
  have refused : ∀ {a} {v : Option Bytes}, prepare.Prepare.step (X := X.ext) inst s y ⦃ r => r.2.stage = .Ended ∧
      ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (v.elim l fun v => { l with left := some (some v) }) ⦄ →
      prepare.Prepare.round (X := X.ext) inst s y ⦃ Steps (PartyAt (G := G) X inst key share) (fun _ _ => False) BatchEnds
        (.done (.error a) (v.elim l fun v => { l with left := some (some v) })) ⦄ := fun q =>
    spec_mono (round_of_step q) fun r ⟨s1, ⟨e, b, e1, e2⟩, e3, _⟩ => ⟨b, e1, e2 l, e3.trans e, stored_left hl _⟩
  obtain ⟨H, ⟨At, k, hP, hB, h, rfl⟩ | ⟨κ, h, rfl⟩ | ⟨keep, word, told, o, hw, ⟨own, hs, h, ho, rfl⟩ | ⟨hs, h, hq, rfl⟩⟩⟩ := h
  · have W := h.2.1
    rw [earlyK_reply X H l k false _ (W.back rfl) _ _ fun n0 x hx => first_ct X hK W.ch.group.sound n0 W.early.2.1 hx]
    cases e : H.testAt X (unframe (bytes y.val)).1 (unframe (bytes y.val)).2 with
    | error a => exact refused (early_refused h y e)
    | ok x =>
      refine spec_mono (round_of_step (early_step hP hB h (x := x) e l.host)) fun r ⟨s1, ⟨_, q⟩, e1, _, _, e2⟩ => ?_
      dsimp only
      split_ifs at q ⊢ with sp
      · exact ⟨_, q.1, rfl, e1.trans q.2, hl⟩
      rw [line_same W.batch, show nextAt X .live H l.host x _ = H.afterAt X l.host x (unframe (bytes y.val)).1 from if_neg (by simp)] at *
      have T := took_afterAt X H l.host x (unframe (bytes y.val)).1
      generalize H.afterAt X l.host x (unframe (bytes y.val)).1 = H' at *
      generalize k _ _ = f at q ⊢
      cases f with
      | done => exact q.elim
      | ask y => exact y.elim
      | fail => exact ⟨_, q.1, names_fault _ _, e1.trans q.2, hl⟩
      | send m k' =>
        obtain ⟨v, ev, q⟩ := q
        rw [early_send]
        by_cases lk : (m.step matches .commit) = true
        · obtain ⟨-, fl, q⟩ := (if_pos lk).mp q
          have fs : (H'.sent' m).l.fields = H'.l.fields := by
            obtain ⟨_, _, _, _, step⟩ := m
            cases step <;> simp at lk
            rfl
          have il : (H'.sent' m).IsLast ↔ H'.l.party ∉ H'.l.task.signers := by
            rw [Here.IsLast, fs, fl]; simp [show (H'.sent' m).l.party = H'.l.party from rfl]
          by_cases c : H'.l.party ∈ H'.l.task.signers
          · obtain ⟨q1, q2⟩ := (if_neg fun a => a.2 c).mp q
            obtain ⟨κ, a, b⟩ := q2 c
            obtain ⟨o, st, -⟩ := b.outputs
            obtain rfl : k' = fun _ _ => .done κ := funext fun c => funext (a c)
            refine (congrArg (Steps _ _ _ · r) (if_neg fun u => il.1 u c)).mpr ?_
            simp only [Steps, hl]
            refine ⟨v, q1, ev.trans (sent_getD ..), H'.sent' m, .inr (.inl ⟨κ, e2 (by simp [show s1.stage = _ from st]) ▸ b, ?_⟩)⟩
            exact congrArg (earlyK X _ _ · _) lk
          · obtain ⟨q1, q2⟩ := (if_pos ⟨by simp, c⟩).mp q
            refine (congrArg (Steps _ _ _ · r) (if_pos (il.2 c))).mpr ?_
            exact ⟨none, v, q1, ⟨rfl, ev⟩, e1.trans q2, hl⟩
        · obtain ⟨q1, -, q2, q3⟩ := (if_neg lk).mp q
          obtain ⟨p, st, -⟩ := q3.2.2
          refine (congrArg (Steps _ _ _ · r) (if_neg q2)).mpr ?_
          simp only [Steps, hl]
          refine ⟨v, q1, ev.trans (sent_getD ..), H'.sent' m, .inl ⟨At, k', T.t ▸ hP, T.t ▸ hB, e2 (by simp [show s1.stage = _ from st]) ▸ q3, ?_⟩⟩
          exact congrArg (earlyK X _ _ · _) (Bool.eq_false_iff.2 lk)
  · have n16 : 16 ≤ H.l.n := by rw [h.link.1]; unfold lockAt; split <;> omega
    obtain ⟨o, st, -⟩ := h.outputs
    rw [earlyK_reply X H l _ true _ (back_of_quiet X h.quiet) _ _ fun n0 => absurd n0 (by omega)]
    cases e : H.testAt X (unframe (bytes y.val)).1 (unframe (bytes y.val)).2 with
    | error a => exact refused (late_refused h.ch h.waits h.flies (by omega) (by simp [st]) y e)
    | ok x =>
      have T := took_afterAt X H l.host x (unframe (bytes y.val)).1
      refine spec_mono (round_of_step (locked_step (role := .live) (by simp) h (x := x) e l.host (H₁ := passedAt (H.afterAt X l.host x (unframe (bytes y.val)).1)) rfl
        (by rw [← (T.kept (by omega)).2.1]; unfold passedAt; split <;> rfl))) fun r ⟨s1, ⟨_, v, o', own, q1, q2, q3, q4, q5, q6⟩, _, _, _, e2⟩ => ?_
      dsimp only at q1 q2 q3 q4 q5 q6 ⊢
      rw [if_neg fun sp => by have := sp.1; omega, line_same h.batch, early_done, batchRest, pass_next (T.t ▸ h.batch), Ev.get_bind, images_passed h T,
        ← bind_pure (late _ _ _ _), loading_eq, late_send]
      refine (congrArg (Steps _ _ _ · r) (if_neg ?_)).mpr ?_
      · show ¬ (sentL _ _ _).IsLast
        simp [Here.IsLast, q4.fields.1 rfl]
      simp only [Steps, hl]
      exact ⟨v, q1, q2.trans (sent_getD ..), _, .inr (.inr ⟨_, _, _, o', e2 (by simp [show s1.stage = _ from q3]) ▸ q5, .inl ⟨own, e2 (by simp [show s1.stage = _ from q3]) ▸ q3, e2 (by simp [show s1.stage = _ from q3]) ▸ q4, q6, rfl⟩⟩)⟩
  · obtain ⟨skew, hc⟩ := h.ch
    have n1 := h.link.1
    obtain ⟨S, K, et⟩ := h.task
    rw [lateK_reply X H l _ _ false _ (hw.back rfl) _ _ (by omega)]
    cases e : H.testAt X (unframe (bytes y.val)).1 (unframe (bytes y.val)).2 with
    | error a => exact refused (late_refused hc hw.waits hw.flies (by omega) (by simp [hs]) y e)
    | ok x =>
      refine spec_mono (round_of_step (spread_step h hw ho hs (x := x) e l.host ((if_neg (by simp)).mpr rfl))) fun r ⟨s1, ⟨_, q⟩, e1, _, _, e2⟩ => ?_
      have T := took_afterAt X H l.host x (unframe (bytes y.val)).1
      dsimp only at q ⊢
      rw [if_neg fun sp => by have := sp.1; omega, line_same ⟨S, _, et⟩, afterLoad]
      cases ea : fit G.point H.l.task.parties H.l.task.f (H.landingAt X x (unframe (bytes y.val)).1).lst with
      | none =>
        rw [ea] at q
        refine ⟨_, q.1, ?_, e1.trans q.2, hl⟩
        simp only [Here.why, T.n, n1, T.t, et, show (H.afterAt X l.host x (unframe (bytes y.val)).1).l.attempts = 0 by rw [T.link]; exact h.link.2.2.1]
        rfl
      | some a =>
        rw [ea] at q
        obtain ⟨v, q1, q2, q3, q4, q5, q6⟩ := q
        rw [Option.elim, late_send]
        refine (congrArg (Steps _ _ _ · r) (if_neg ?_)).mpr ?_
        · show ¬ (sentL _ _ _).IsLast
          simp [Here.IsLast, q4.fields.2 rfl, mem_olds.2 q4.old]
        simp only [Steps, hl]
        refine ⟨v, q1, q2.trans (sent_getD ..), _, .inr (.inr ⟨_, _, _, o, e2 (by simp [show s1.stage = _ from q3]) ▸ q5, .inr ⟨e2 (by simp [show s1.stage = _ from q3]) ▸ q3, e2 (by simp [show s1.stage = _ from q3]) ▸ q4, q6, ?_⟩⟩)⟩
        rw [← T.t]; rfl
  · obtain ⟨skew, hc⟩ := h.ch
    have n1 := h.link.1
    obtain ⟨S, K, et⟩ := h.task
    rw [lateK_reply X H l _ _ false _ (hw.back rfl) _ _ (by omega)]
    cases e : H.testAt X (unframe (bytes y.val)).1 (unframe (bytes y.val)).2 with
    | error a => exact refused (late_refused hc hw.waits hw.flies (by omega) (by simp [hs]) y e)
    | ok x =>
      refine spec_mono (round_of_step (listed_step (role := .live) (by simp) h hw hq hs (x := x) e l.host)) fun r ⟨s1, ⟨_, st, q⟩, e1, _⟩ => ?_
      have T := took_afterAt X H l.host x (unframe (bytes y.val)).1
      dsimp only at q ⊢
      rw [if_neg fun sp => by have := sp.1; omega, line_same ⟨S, _, et⟩, afterListed]
      cases ea : fit G.point H.l.task.parties H.l.task.f (H.landingAt X x (unframe (bytes y.val)).1).lst with
      | none =>
        rw [ea] at q
        refine ⟨_, q, ?_, e1.trans st, hl⟩
        simp only [Here.why, T.n, n1, T.t, et, show (H.afterAt X l.host x (unframe (bytes y.val)).1).l.attempts = 0 by rw [T.link]; exact h.link.2.2.1]
        rfl
      | some a =>
        rw [ea] at q
        obtain ⟨b, v, q1, q2, q3⟩ := q
        rw [Option.elim, late_ask X _ l keep _ _ _ (serve_matrix ..), late_done]
        exact ⟨some b, v, q1, ⟨by rw [q2]; rfl, b, rfl, _, q3⟩, e1.trans st, hl⟩
end Refine.Moulin.Prep
