import Refine.MoulinHelped.Proof.Reshare.Round
import Refine.MoulinHelped.Proof.Task.Spec
open Common MoulinHelped
/-! # The rounds of a party of resharing -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Helped.Reshare
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open moulin_helped.reshare (Reshare)
variable {G : Setup} {X : Tables} {role : Role} {p : Fixed G} {s : Reshare} {H : Here G}

/-- What the tests of a reply give: at a party the outcome of the model's tests, and at the follower each cut of the common part. -/
def Lands (X : Tables) (role : Role) (H : Here G) (y : Bytes × Bytes) (good : Cut G → wire.Landed → Prop) (r : core.result.Result wire.Landed Abort) : Prop :=
  if role = .live then match H.testAt X y.1 y.2 with
    | .ok x => ∃ d, r = .Ok d ∧ good x d
    | .error (h, w) => ∃ a, r = .Err a ∧ ∀ l : Line, Names a h (w.elim l fun z => { l with left := some (some z) })
  else ∀ pv x, y.2 = [] → H.l.cut y.1 pv = some x → ∃ d, r = .Ok d ∧ good x d
theorem lands_of {K : Here G} {y good r} (hr : role ≠ .replay) (h : Takes X role K y good r) (hl : K.l = H.l) (ht : K.testAt X y.1 y.2 = H.testAt X y.1 y.2)
    (hn : H.l.n ≠ 3) : Lands X role H y (fun x d => Got role H d x y.1 ∧ good x) r := by
  unfold Lands Got
  simp only [if_neg hn]
  cases role with
  | replay => exact absurd rfl hr
  | live => simp only [Takes, hl, ht] at h; exact (if_pos rfl).mpr h
  | follower =>
    simp only [Takes, hl] at h
    refine (if_neg nofun).mpr fun pv x e hx => ?_
    rw [if_pos ⟨((cut_isSome _ _ _).1 (by rw [hx]; rfl)).1, e⟩] at h
    exact h.imp fun d a => ⟨a.1, a.2 _ x hx⟩
theorem land_spec {y} (h : At X role p s H y) (inc : Slice U8) : @land X.ext s inc ⦃ r => let u := unframe (bytes inc.val)
    Closed r.2 ∧ Lands X role H u (fun x d => Got role H d x u.1 ∧
      ChannelIs role (decide (H.l.n = 1)) 0 r.2 { coded H with l := H.linkAt X x u.1 }) r.1 ⦄ := by
  obtain ⟨B, -⟩ := h.base
  have rd : s.ch.round.val = H.l.n + 1 := by have := B.round; unfold coded at this; split at this <;> exact this
  have nr : role ≠ .replay := by rcases B.who with a | a <;> simp [a]
  have ap : Disjoint H.l.task.parties H.l.task.receivers := by have := disjoint_old_new B.sound.task; unfold coded at this; split at this <;> exact this
  have ne (n : H.l.n ≠ 0) : ¬ s.ch.round = 1#usize := fun e => n (by rw [e] at rd; simpa using rd.symm)
  unfold land coded
  cases h with
  | greet w n =>
    rw [if_pos (UScalar.eq_of_val_eq (by rw [rd, n]; rfl)), if_pos (by omega), decide_eq_false (by omega)]
    exact spec_mono (w.base.ch.open_spec w.flies w.waits ⟨n, w.base.plain.1⟩ (first_flies role w.base.sound n w.base.plain.2).2 (w.base.task.session X) inc)
      fun r hr => ⟨hr.2.1, lands_of nr hr.1 rfl rfl (by omega)⟩
  | deal w n =>
    rw [if_neg (ne (by omega)), if_pos (by omega), decide_eq_true n]
    exact spec_mono (w.base.ch.take_spec w.flies w.waits (by omega) inc) fun r hr => ⟨hr.2.1, lands_of nr hr.1 rfl rfl (by omega)⟩
  | lock w n =>
    rw [if_neg (ne (by omega)), if_pos (by omega), decide_eq_false (by omega)]
    exact spec_mono (w.base.ch.take_spec w.flies w.waits (by omega) inc) fun r hr => ⟨hr.2.1, lands_of nr hr.1 rfl rfl (by omega)⟩
  | test w n _ i ec | stored w n i ec =>
    rw [if_neg (ne (by omega)), if_neg (by omega), decide_eq_false (by omega)]
    exact spec_mono (w.base.ch.take_spec w.flies w.waits (show H.l.n ≠ 0 by omega) inc) fun r hr =>
      ⟨hr.2.1, lands_of nr hr.1 rfl (test_forgot ap i ec _ _) (by omega)⟩
  | sum b n i q f =>
    rw [if_neg (ne (by omega)), if_neg (by omega), decide_eq_false (by omega)]
    have e : H.l.fields = [.sum (partyList H.l.task) (formA ++ formB)] := by rw [fields_eq (l := H.l) b.t b.plain.2, n]; rfl
    refine spec_mono (b.ch.take_split e slimA slimB f (show H.l.n ≠ 0 by omega) (show H.l.n ≤ _ by omega) inc) fun r ⟨a, c, _⟩ => ⟨c, ?_⟩
    replace a : match H.l.cut (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 with
      | some x => ∃ d, r.1 = .Ok d ∧ SplitIs H.l d formA formB (unframe (bytes inc.val)).1 ∧
          ChannelIs role false 0 r.2 { forgot H with l := H.linkAt X x (unframe (bytes inc.val)).1 }
      | none => r.1 = .Err .Malformed ∧ r.2.round = s.ch.round := a
    unfold Lands Got
    simp only [if_pos n]
    split
    · cases hx : H.l.cut (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 with
      | none => rw [hx] at a; simp only [Here.testAt, hx]; exact ⟨_, a.1, fun _ => rfl⟩
      | some x => rw [hx] at a; rw [testAt_one e hx]; exact a.imp fun d u => ⟨u.1, ⟨u.2.1, _, hx⟩, u.2.2⟩
    · intro pv x e0 hx
      obtain rfl : pv = [] := ((cut_one e).1 (by rw [hx]; rfl)).2
      rw [e0, hx] at a
      exact a.imp fun d u => ⟨u.1, ⟨u.2.1, _, hx⟩, u.2.2⟩
theorem closed_round (h : Closed s.ch) (inc : Slice U8) : Reshare.round (X := X.ext) s inc ⦃ r => r.1 = .Err .OutOfTurn ∧ Closed r.2.ch ⦄ := by
  rw [@round_eq X.ext]
  refine spec_bind (Pₘ := fun r => r.1 = .Err .OutOfTurn ∧ Closed r.2) ?_ fun ⟨r, c⟩ ⟨a, b⟩ => ?_
  · unfold land
    split
    · exact spec_mono (h.open_spec s.task inc) fun r ⟨a, b⟩ => ⟨a, b ▸ h⟩
    · exact spec_mono (h.take_spec inc) fun r ⟨a, b⟩ => ⟨a, b ▸ h⟩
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
def Live (j : Party G) (key : KeyInfo) (ρ : ℕ) (new : Bytes) (kem : Dig) (s : Reshare) (x : Stage G (Last Unit)) : Prop :=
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
    obtain ⟨st, -, v, a, b⟩ := h
    rw [late_send]
    dsimp only
    split_ifs at b ⊢ with u u'
    · exact ⟨_, v, b.1, ⟨rfl, congrArg _ a.symm⟩, .inl ⟨rfl, b.2.1⟩, hl⟩
    all_goals
      simp only [Steps, hl]
      exact ⟨v, b.1, by rw [a, ← sent_getD]; simp [u'], .inr ⟨S, share, _, _, by exact hj, b.2, congrArg (fun z => Stage.waits (lateK X _ keep k z pure)) (by revert st; cases y.step <;> exact id)⟩⟩
  | ask z k =>
    cases z with
    | store key' sh =>
      obtain ⟨rfl, e, u, v, y, a1, a2, a3, -, a5⟩ := h
      rw [late_ask X H l keep _ k pure (y := ()) (l' := { l with stored := some (storedAt ⟨S, key, ρ, new, kem, share⟩ H (sh keep)) }) rfl, e, late_send]
      dsimp only
      refine Eq.mpr (congrArg (Steps _ _ _ · r) (if_neg u)) ?_
      exact ⟨_, v, a1, a2.trans (sent_getD ..).symm, ⟨y, rfl, hj ▸ a5 rfl⟩, .inr ⟨S, share, _, _, by exact hj, a3, rfl⟩⟩
    | _ => exact h.elim
theorem At.task {y} (h : At X role p s H y) : H.l.task = p.t ∧ H.l.attempts = 0 ∧ Sound H.l.task := by
  have := h.base.1; unfold coded at this; split at this <;> exact ⟨this.t, this.plain.2, this.sound⟩
theorem not_spent (h : H.l.task = p.t) (x) : ¬ H.SpentAt X x := fun u => u.2.1 (by rw [h]; rfl)
theorem line_same (h : H.l.task = p.t) (l : Line) : H.lineAfter l = l := if_neg (by rw [h]; simp)
/-- The step after a reply that has passed its tests. -/
def onward (X : Tables) (p : Fixed G) (H : Here G) (c : Broadcast G) (lst : Party G → MoulinMajority.Vals) (l : Line) : Pos G → Outcome G (Last Unit)
  | .early k _ => next X ((early X.K (k c lst) >>= rest X p.key p.ρ p.share).run H).run l
  | .late keep k => next X ((late X.K keep (serve keep) (k c lst) >>= pure).run H).run l
  | .stored _ => .done (.ok (.done (), H)) l
/-- The step of the program that waits, on a reply that passes its tests or fails them. -/
theorem waiter_reply (hK : Sized X.K) {y} (h : At X .live p s H y) (common private' : Bytes) (l : Line) :
    next X (waiter X p H y (some (common, private'))) l = match H.testAt X common private' with
      | .error (e, w) => .done (.error e) (w.elim l fun y => { l with left := some (some y) })
      | .ok x => onward X p (H.afterAt X l.host x common) (H.landingAt X x common).r (H.landingAt X x common).lst l y := by
  have back := h.base.2.2.2.1 rfl
  obtain ⟨ht, h0, so⟩ := h.task
  have late' (keep k) (n : H.l.n ≠ 0) := lateK_reply X H l keep k false (pure : Last Unit → Run G _) back common private' n
  cases y with
  | early k lock =>
    rw [waiter, earlyK_reply X H l k lock _ back common private' fun n x hx => first_ct X hK so n h0 hx]
    rcases H.testAt X common private' with ⟨e, w⟩ | x
    · rfl
    · dsimp only; rw [if_neg (not_spent ht _), line_same ht]; rfl
  | late keep k =>
    rw [waiter, late' keep k (by cases h <;> omega)]
    rcases H.testAt X common private' with ⟨e, w⟩ | x
    · rfl
    · dsimp only; rw [if_neg (not_spent ht _), line_same ht]; rfl
  | stored keep =>
    rw [waiter, late' keep _ (by cases h; omega)]
    rcases H.testAt X common private' with ⟨e, w⟩ | x
    · rfl
    · dsimp only; rw [if_neg (not_spent ht _), line_same ht]; rfl
/-- A round of a party that waits. -/
theorem live_round (hG : Laid G) {y} (h : At X .live p s H y) (inc : Slice U8) {o : Host} (ho : o.seed = p.kem) :
    Reshare.round (X := X.ext) s inc ⦃ r => let u := unframe (bytes inc.val); match H.testAt X u.1 u.2 with
      | .error (e, w) => ∃ a, r.1 = .Err a ∧ Closed r.2.ch ∧ ∀ l : Line, Names a e (w.elim l fun z => { l with left := some (some z) })
      | .ok x => Went X .live p (H.afterAt X o x u.1) (H.landingAt X x u.1).r (H.landingAt X x u.1).lst r y ⦄ := by
  rw [@round_eq X.ext]
  refine spec_bind (land_spec h inc) fun ⟨r, c⟩ ⟨cl, t⟩ => ?_
  replace t := (if_pos rfl).mp t
  dsimp only at t ⊢
  split at t
  · rename_i x ex
    obtain ⟨d, rfl, hd, hc⟩ := t
    simp only [ex]
    exact went hG h (fun _ => ho) hc cl hd
  · rename_i e w ex
    obtain ⟨a, rfl, ha⟩ := t
    simp only [ex]
    exact (spec_ok _).2 ⟨a, rfl, cl, ha⟩
theorem stored_none {w : Option Bytes} {l : Line} (h : l.stored = none) : (w.elim l fun z => { l with left := some (some z) }).stored = none := by
  cases w <;> exact h
theorem live_rounds (hG : Laid G) (hK : Sized X.K) : Rounds X (some kem) (Live X j key ρ new kem) (keeps X j key ρ new) ends
    fun s y _ => Reshare.round (X := X.ext) s y := by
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
      have kt := k.t.trans h.task.1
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
theorem live_confirm (hK : Sized X.K) : Confirming X (some kem) (Live X j key ρ new kem) (Reshare.confirm (X := X.ext)) := by
  refine ⟨fun s k inc l h g => ?_, fun s k inc h => ?_⟩
  · obtain ⟨h, -⟩ | ⟨S, share, H, y, hj, h, e⟩ := h
    · cases h
    cases y with
    | stored keep =>
      obtain rfl := Stage.confirms.inj e
      rw [show unframe (bytes inc.val) = ((unframe (bytes inc.val)).1, (unframe (bytes inc.val)).2) from rfl, waiter_reply hK h]
      cases h with
      | stored w n i ec =>
      unfold Reshare.confirm
      rw [require_eq, if_pos (decide_eq_true (UScalar.eq_of_val_eq (by rw [w.base.round, show (forgot H).l.n = 8 from n]; rfl)))]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      refine spec_bind (w.base.ch.take_spec w.flies w.waits (show H.l.n ≠ 0 by omega) inc) fun ⟨r, c⟩ ⟨t, _⟩ => ?_
      dsimp only [Takes] at t
      rw [test_forgot (H := H) (disjoint_old_new w.base.sound.task) i ec] at t
      split at t
      · rename_i x ex
        obtain ⟨d, rfl, -⟩ := t
        simp only [ex, uncurry_apply_pair, bind_tc_ok, spec_ok]; exact ⟨rfl, g.2.1, rfl⟩
      · rename_i e w ex
        obtain ⟨a, rfl, ha⟩ := t
        simp only [ex, uncurry_apply_pair, bind_tc_ok, residual_eq, spec_ok]; exact ⟨a, rfl, ha l, stored_none g.2.1⟩
    | _ => cases e
  · unfold Reshare.confirm
    rw [require_eq]
    by_cases r7 : s.ch.round = 9#usize
    swap
    · rw [if_neg (by simpa using r7)]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq, spec_ok]
    have cl : Closed s.ch := by
      obtain (⟨h, -⟩ | ⟨S, share, H, y, -, h, e⟩) | ⟨-, h⟩ | ⟨S, share, H, y, -, -, e⟩ := h
      · cases h
      · have : s.ch.round.val = H.l.n + 1 := by have := h.base.1.round; unfold coded at this; split at this <;> exact this
        rw [r7] at this
        cases h <;> first | (simp at this; omega) | cases e
      · exact h
      · cases y <;> cases e
    rw [if_pos (decide_eq_true r7)]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (cl.take_spec inc) fun ⟨r, c⟩ ⟨a, _⟩ => ?_
    obtain rfl : r = _ := a
    simp only [uncurry_apply_pair, bind_tc_ok, residual_eq, spec_ok]
end Refine.Helped.Reshare
