import Refine.MoulinMajority.Proof.Channel.Take
import Refine.MoulinMajority.Proof.Reshare.Round
import Refine.MoulinMajority.Proof.Task.Spec
open Common MoulinMajority
/-! # The rounds of a party of resharing -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Moulin.Reshare
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {X : Tables} {role : Role} {p : Fixed G} {s : reshare.Reshare} {H : Here G}

/-- The tests of a reply. -/
theorem land_spec {y} (h : At X role p s H y) (inc : Slice U8) : reshare.Reshare.land (X := X.ext) s inc ⦃ r => let u := unframe (bytes inc.val)
    ∃ c, r.2 = { s with ch := c } ∧ Closed c ∧
      Takes X role H u (fun x => ChannelIs role (decide (H.l.n = 1)) 0 c { H with l := H.linkAt X x u.1 }) r.1 ⦄ := by
  have W := h.waiting.1
  have rd := W.base.round
  unfold reshare.Reshare.land
  by_cases n : H.l.n = 0
  · rw [if_pos (UScalar.eq_of_val_eq (by rw [rd, n]; rfl))]
    exact spec_bind (W.base.ch.open_spec W.flies W.waits ⟨n, W.base.plain.1⟩ (first_flies role W.base.sound n W.base.plain.2).2 (W.base.task.session X) inc)
      fun ⟨r, c⟩ hr => (spec_ok _).2 ⟨c, rfl, hr.2.1, hr.1⟩
  · rw [if_neg fun e => n (by rw [e] at rd; simpa using rd.symm)]
    exact spec_bind (W.base.ch.take_spec W.flies W.waits n inc) fun ⟨r, c⟩ hr => (spec_ok _).2 ⟨c, rfl, hr.2.1, hr.1⟩
theorem closed_round (h : Closed s.ch) (inc : Slice U8) : reshare.Reshare.round (X := X.ext) s inc ⦃ r => r.1 = .Err .OutOfTurn ∧ Closed r.2.ch ⦄ := by
  refine round_of_step ?_
  rw [@step_eq X.ext]
  refine spec_bind (Pₘ := fun r => r.1 = .Err .OutOfTurn ∧ Closed r.2.ch) ?_ fun ⟨r, s'⟩ ⟨a, b⟩ => ?_
  · unfold reshare.Reshare.land
    split
    · exact spec_bind (h.open_spec s.task inc) fun ⟨r, c⟩ ⟨a, b⟩ => (spec_ok _).2 ⟨a, by obtain rfl : c = _ := b; exact h⟩
    · exact spec_bind (h.take_spec inc) fun ⟨r, c⟩ ⟨a, b⟩ => (spec_ok _).2 ⟨a, by obtain rfl : c = _ := b; exact h⟩
  · obtain rfl : r = _ := a
    exact (spec_ok _).2 ⟨rfl, b⟩
theorem names_fault (w : Fault) (l : Line) : Names (faultOf w) (.failed w) l := by cases w <;> rfl

variable (X)
/-- The program that waits at a position. -/
def waiter (p : Fixed G) (H : Here G) : Pos G → Waiting G (Last Unit)
  | .early k lock => earlyK X H k lock (rest X p.key p.ρ p.share)
  | .late keep k => lateK X H keep k false pure
  | .stored keep => lateK X H keep (afterStore p.key p.ρ) false pure
def stageOf (p : Fixed G) (H : Here G) : Pos G → Stage G (Last Unit)
  | .stored keep => .confirms (waiter X p H (.stored keep)) | y => .waits (waiter X p H y)
/-- Party j of a resharing of this key to committee ρ. -/
def Live (j : Party G) (key : KeyInfo) (ρ : ℕ) (new : Bytes) (kem : Dig) (s : reshare.Reshare) (x : Stage G (Last Unit)) : Prop :=
  x = .ended ∧ Closed s.ch ∨ ∃ S share H y, H.l.party = j ∧ At X .live ⟨S, key, ρ, new, kem, share⟩ s H y ∧ x = stageOf X ⟨S, key, ρ, new, kem, share⟩ H y
variable {X} {j : Party G} {key : KeyInfo} {ρ : ℕ} {new : Bytes} {kem : Dig}
abbrev keeps (X : Tables) (j : Party G) (key : KeyInfo) (ρ : ℕ) (new : Bytes) (s : Option committee.Share) (x : Stored) : Prop :=
  ∃ s' ∈ s, ShareIs X s' j { key with committee := ρ } new x
abbrev ends (s : Option committee.Share) (m : Bytes) (b : Last Unit) (_ : Here G) : Prop := s = none ∧ b = .last m
theorem steps_late {S share keep f r} {l : Line} (hj : H.l.party = j) (hl : l.stored = none)
    (h : WentLate X .live ⟨S, key, ρ, new, kem, share⟩ H keep f r) : Steps (Live X j key ρ new kem) (keeps X j key ρ new) ends
      (next X ((late X.K keep (serve keep) f >>= pure).run H).run l) r := by
  cases f with
  | done => exact h.elim
  | fail => exact ⟨_, h.1, names_fault _ _, .inl ⟨rfl, h.2⟩, hl⟩
  | send y k =>
    obtain ⟨st, v, a, b⟩ := h
    rw [late_send]
    dsimp only
    split_ifs at b ⊢ with u u'
    · exact ⟨_, v, b.1, ⟨rfl, congrArg _ a.symm⟩, .inl ⟨rfl, b.2.1⟩, hl⟩
    all_goals
      simp only [Steps, hl]
      exact ⟨v, b.1, by rw [a, ← sent_getD]; simp [u'], .inr ⟨S, share, _, _, by exact hj, b.2, by rw [st]; rfl⟩⟩
  | ask z k =>
    cases z with
    | store key' sh =>
      obtain ⟨rfl, e, u, v, y, a1, a2, a3, -, a5⟩ := h
      rw [late_ask X H l keep _ k pure (y := ()) (l' := { l with stored := some (storedAt ⟨S, key, ρ, new, kem, share⟩ H (sh keep)) }) rfl, e, late_send]
      dsimp only
      refine Eq.mpr (congrArg (Steps _ _ _ · r) (if_neg u)) ?_
      exact ⟨_, v, a1, a2.trans (sent_getD ..).symm, ⟨y, rfl, hj ▸ a5 rfl⟩, .inr ⟨S, share, _, _, by exact hj, a3, rfl⟩⟩
    | _ => exact h.elim
theorem not_spent {e} (h : Base X role p e s H) (x) : ¬ H.SpentAt X x := fun u => u.2.1 h.attempts
theorem line_same {e} (h : Base X role p e s H) (l : Line) : H.lineAfter l = l := if_neg (by rw [h.t]; simp)
/-- The step after a reply that has passed its tests. -/
def onward (X : Tables) (p : Fixed G) (H : Here G) (c : Broadcast G) (lst : Party G → Vals) (l : Line) : Pos G → Outcome G (Last Unit)
  | .early k _ => next X ((early X.K (k c lst) >>= rest X p.key p.ρ p.share).run H).run l
  | .late keep k => next X ((late X.K keep (serve keep) (k c lst) >>= pure).run H).run l
  | .stored _ => .done (.ok (.done (), H)) l
/-- The step of the program that waits, on a reply that passes its tests or fails them. -/
theorem waiter_reply (hK : Sized X.K) {y} (h : At X .live p s H y) (common private' : Bytes) (l : Line) :
    next X (waiter X p H y (some (common, private'))) l = match H.testAt X common private' with
      | .error (e, w) => .done (.error e) (w.elim l fun y => { l with left := some (some y) })
      | .ok x => onward X p (H.afterAt X l.host x common) (H.landingAt X x common).r (H.landingAt X x common).lst l y := by
  have W := h.waiting.1
  have late' (keep k) (n : H.l.n ≠ 0) := lateK_reply X H l keep k false (pure : Last Unit → Run G _) W.back common private' n
  cases y with
  | early k lock =>
    rw [waiter, earlyK_reply X H l k lock _ W.back common private' fun n x hx => first_ct X hK W.base.sound n W.base.plain.2 hx]
    rcases H.testAt X common private' with ⟨e, w⟩ | x
    · rfl
    · dsimp only; rw [if_neg (not_spent W.base _), line_same W.base]; rfl
  | late keep k =>
    rw [waiter, late' keep k (by cases h <;> omega)]
    rcases H.testAt X common private' with ⟨e, w⟩ | x
    · rfl
    · dsimp only; rw [if_neg (not_spent W.base _), line_same W.base]; rfl
  | stored keep =>
    rw [waiter, late' keep _ (by cases h; omega)]
    rcases H.testAt X common private' with ⟨e, w⟩ | x
    · rfl
    · dsimp only; rw [if_neg (not_spent W.base _), line_same W.base]; rfl
/-- A round of a party that waits. -/
theorem live_round (hG : Laid G) {y} (h : At X .live p s H y) (inc : Slice U8) {o : Host} (ho : o.seed = p.kem) :
    reshare.Reshare.round (X := X.ext) s inc ⦃ r => let u := unframe (bytes inc.val); match H.testAt X u.1 u.2 with
      | .error (e, w) => ∃ a, r.1 = .Err a ∧ Closed r.2.ch ∧ ∀ l : Line, Names a e (w.elim l fun z => { l with left := some (some z) })
      | .ok x => Went X .live p (H.afterAt X o x u.1) (H.landingAt X x u.1).r (H.landingAt X x u.1).lst r y ⦄ := by
  refine round_of_step ?_
  rw [@step_eq X.ext]
  refine spec_bind (land_spec h inc) fun ⟨r, s'⟩ ⟨c, e, cl, t⟩ => ?_
  obtain rfl : s' = _ := e
  dsimp only [Takes] at t ⊢
  split at t
  · rename_i x ex
    obtain ⟨d, rfl, hd, hc⟩ := t
    simp only [ex]
    exact spec_mono (went hG h (fun _ => ho) hc cl hd) fun _ w => w.leave
  · rename_i e w ex
    obtain ⟨a, rfl, ha⟩ := t
    simp only [ex]
    exact (spec_ok _).2 ⟨a, rfl, cl, ha⟩
theorem stored_none {w : Option Bytes} {l : Line} (h : l.stored = none) : (w.elim l fun z => { l with left := some (some z) }).stored = none := by
  cases w <;> exact h
theorem live_rounds (hG : Laid G) (hK : Sized X.K) : Rounds X (some kem) (Live X j key ρ new kem) (keeps X j key ρ new) ends
    fun s y _ => reshare.Reshare.round (X := X.ext) s y := by
  refine ⟨fun s k inc seed l h g => ?_, fun s inc _ h => ?_, fun s k inc seed l h g => ?_⟩
  · obtain ⟨h, -⟩ | ⟨S, share, H, y, hj, h, e⟩ := h
    · cases h
    have ns : ∀ keep, y ≠ .stored keep := fun keep u => by subst u; cases e
    obtain rfl : k = waiter X _ H y := by cases y <;> first | exact Stage.waits.inj e | exact absurd rfl (ns _)
    refine spec_mono (live_round hG h inc (o := l.host) (g.2.2.1 _ rfl)) fun r hr => ?_
    rw [show unframe (bytes inc.val) = ((unframe (bytes inc.val)).1, (unframe (bytes inc.val)).2) from rfl, waiter_reply hK h]
    dsimp only at hr ⊢
    revert hr
    rcases H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 with ⟨e, w⟩ | x <;> intro hr
    · obtain ⟨a, a1, a2, a3⟩ := hr
      exact ⟨a, a1, a3 l, .inl ⟨rfl, a2⟩, stored_none g.2.1⟩
    · dsimp only at hr ⊢
      have k := took_afterAt X H l.host x (unframe (bytes inc.val)).1
      have kt := k.t.trans h.waiting.1.base.t
      have ks := k.party.trans hj
      generalize H.afterAt X l.host x (unframe (bytes inc.val)).1 = H1 at *
      cases y with
      | stored keep => exact absurd rfl (ns _)
      | late keep f => exact steps_late ks g.2.1 hr
      | early f lock =>
        dsimp only [Went, onward] at hr ⊢
        split at hr
        · rename_i z k' e
          obtain ⟨u, v, a1, a2, a3⟩ := hr
          rw [e, early_send]
          refine Eq.mpr (congrArg (Steps _ _ _ · r) (if_neg u)) ?_
          simp only [Steps, g.2.1]
          exact ⟨v, a1, a2.trans (sent_getD ..).symm, .inr ⟨S, share, _, _, by exact ks, a3, rfl⟩⟩
        · rename_i κ e
          obtain ⟨rfl, a⟩ := hr
          rw [e, early_done, rest_done X key ρ kt]
          exact steps_late ks g.2.1 a
        · exact hr.elim
  · obtain ⟨-, h⟩ | ⟨S, share, H, y, -, -, e⟩ := h
    · exact spec_mono (closed_round h inc) fun r a => ⟨a.1, .inl ⟨rfl, a.2⟩⟩
    · cases y <;> cases e
  · obtain ⟨h, -⟩ | ⟨S, share, H, y, hj, h, e⟩ := h
    · cases h
    cases y with
    | stored keep =>
      obtain rfl := Stage.confirms.inj e
      refine spec_mono (live_round hG h inc (o := l.host) (g.2.2.1 _ rfl)) fun r hr => ?_
      rw [show unframe (bytes inc.val) = ((unframe (bytes inc.val)).1, (unframe (bytes inc.val)).2) from rfl, waiter_reply hK h]
      dsimp only at hr ⊢
      revert hr
      rcases H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 with ⟨e, w⟩ | x <;> intro hr
      · obtain ⟨a, a1, a2, a3⟩ := hr
        exact ⟨.inl ⟨rfl, a2⟩, a, a1, a3 l⟩
      · exact ⟨.inl ⟨rfl, hr.2⟩, hr.1⟩
    | _ => cases e
theorem live_confirm (hK : Sized X.K) : Confirming X (some kem) (Live X j key ρ new kem) (reshare.Reshare.confirm (X := X.ext)) := by
  refine ⟨fun s k inc l h g => ?_, fun s k inc h => ?_⟩
  · obtain ⟨h, -⟩ | ⟨S, share, H, y, hj, h, e⟩ := h
    · cases h
    cases y with
    | stored keep =>
      obtain rfl := Stage.confirms.inj e
      rw [show unframe (bytes inc.val) = ((unframe (bytes inc.val)).1, (unframe (bytes inc.val)).2) from rfl, waiter_reply hK h]
      cases h with
      | stored w n =>
      unfold reshare.Reshare.confirm
      rw [require_eq, if_pos (decide_eq_true (UScalar.eq_of_val_eq (by rw [w.base.round, n]; rfl)))]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      refine spec_bind (w.base.ch.take_spec w.flies w.waits (by omega) inc) fun ⟨r, c⟩ ⟨t, _⟩ => ?_
      dsimp only [Takes] at t
      split at t
      · rename_i x ex
        obtain ⟨d, rfl, -⟩ := t
        simp only [ex, uncurry_apply_pair, bind_tc_ok, spec_ok]; exact ⟨rfl, g.2.1, rfl⟩
      · rename_i e w ex
        obtain ⟨a, rfl, ha⟩ := t
        simp only [ex, uncurry_apply_pair, bind_tc_ok, residual_eq, spec_ok]; exact ⟨a, rfl, ha l, stored_none g.2.1⟩
    | _ => cases e
  · unfold reshare.Reshare.confirm
    rw [require_eq]
    by_cases r7 : s.ch.round = 7#usize
    swap
    · rw [if_neg (by simpa using r7)]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq, spec_ok]
    have cl : Closed s.ch := by
      obtain (⟨h, -⟩ | ⟨S, share, H, y, -, h, e⟩) | ⟨-, h⟩ | ⟨S, share, H, y, -, -, e⟩ := h
      · cases h
      · have := h.waiting.1.base.round
        rw [r7] at this
        cases h <;> first | (simp at this; omega) | cases e
      · exact h
      · cases y <;> cases e
    rw [if_pos (decide_eq_true r7)]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (cl.take_spec inc) fun ⟨r, c⟩ ⟨a, _⟩ => ?_
    obtain rfl : r = _ := a
    simp only [uncurry_apply_pair, bind_tc_ok, residual_eq, spec_ok]
end Refine.Moulin.Reshare
