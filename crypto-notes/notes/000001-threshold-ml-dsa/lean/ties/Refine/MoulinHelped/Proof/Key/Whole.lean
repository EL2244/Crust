import Refine.MoulinHelped.Proof.Key.Tagged
import Refine.MoulinHelped.Proof.Key.TurnLate
import Refine.MoulinHelped.Proof.Tags.Rounds
open Common MoulinMajority MoulinHelped
/-! # One round of key generation with the tag test, for a party and for the coordinator's follower -/
noncomputable section
namespace Refine.Helped.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Tags
variable {G : Setup} (X : Tables) (role : Role) (ρ : ℕ) (y : Bytes) (sid : Dig) (keep : OutputShares)

abbrev Whole := moulin_helped.keygen.KeyGen
abbrev Gave := core.result.Result (moulin_majority.Step committee.Share) Abort × Whole
def Over (s : Whole) : Prop := s.testing = none ∧ Ended s.inner
/-- The state s waits in H for the reply to a list of the tag test, and the steps go on as k. -/
def TestAt (s : Whole) (H : Here G) (k : Rest G) : Prop := ∃ d key x tt j z, s.testing = some (x, tt) ∧ (1 ≤ j ∧ j ≤ 4) ∧ H.l.n = 26 + j ∧
  H.l.task = .keygen ρ ∧ InTest role 26 H ∧ ChannelIs role false 0 s.inner.ch H ∧ H.spread = false ∧ MadeShare X role y H key x ∧
  key = ⟨0, 0, H.l.task.committee, key.rho, key.t⟩ ∧ TagIs H.l.task (role ≠ .follower) tt 6 (keyTagged d keep) (keep .tagTest) (skip (4253, 2597) d) (fun _ => 0) j z ∧
  k = testRest H.l.task H.l.party 0 6 (keyTagged d) (skip (4253, 2597) d) 0 (storing H.l.task.parties key (keyTagged d)) (4 - j) z
def PastAt (s : Whole) (H : Here G) (k : Rest G) : Prop := s.testing = none ∧ LateAt X role ρ y sid keep s.inner H k ∨ TestAt X role ρ y keep s H k
/-- The steps of these rounds fix no count and no lock. -/
def Quiet : MoulinHelped.Step → Prop | .other | .tag .. => True | _ => False
/-- A round past the commit point gave r. H has taken the reply, and the steps go on as f. -/
def PastTurn (H : Here G) (f : PostCommit G Unit) (r : Gave) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H.why) ∧ Over r.2
  | .send S k => let H' := H.sending (S.body keep) S.echo S.lists S.spread S.step
    Quiet S.step ∧ Sends X role H' (S.body keep) (fun _ => PastAt X role ρ y sid keep r.2 H' k) (r.1, r.2.inner)
  | .ask (.store key share) k => let H' := H.sending {} H.l.task.parties false false .other
    k () = .send { echo := H.l.task.parties } (after28 key) ∧ key = ⟨0, 0, H.l.task.committee, key.rho, key.t⟩ ∧ ∃ x v, r.1 = .Ok (.Done x v) ∧
      SharedIs (G := G) X x.public H.l.digest key y ∧ (role = .live → ShareIs X x H.l.party key y (storedAt H key (share keep))) ∧
      bytes v.val = sentAt X role H' {} ∧ ¬ H'.IsLast ∧ ChannelIs role false 0 r.2.inner.ch H' ∧ Waiting' X role r.2.inner H' ∧
      r.2.testing = none ∧ H.l.n = 31
  | _ => False

variable {X role ρ y sid keep} {kem : Dig} {C : engine.Engine → Here G → ℕ → CheckRest G → Prop} {s : Whole} {H : Here G}
theorem Spare.more {s : keygen.KeyGen} (h : Spare s) (m) : Spare { s with more := m } := h.imp fun _ u => ⟨u.1, fun v => (u.2 v).imp fun _ k => k.congr⟩
theorem Ended.more {s : keygen.KeyGen} (h : Ended s) (m) : Ended { s with more := m } := ⟨h.1, fun a => (h.2 a).more m⟩
theorem Waiting'.more {s : keygen.KeyGen} (h : Waiting' X role s H) (m) : Waiting' X role { s with more := m } H :=
  ⟨h.waits, h.flies, h.back, h.start⟩
theorem EarlyTurn.more {f r} (h : EarlyTurn X role kem C ρ y H f r) (m) : EarlyTurn X role kem C ρ y H f (r.1, { r.2 with more := m }) := by
  cases f with
  | fail => exact ⟨h.1, h.2.more m⟩
  | send S k => obtain ⟨a, v, b, c, d, e, f⟩ := h; exact ⟨a, v, b, c, d, e.with e.ch m, f.more m⟩
  | done κ => obtain ⟨a, a', v, b, c, d, e, f⟩ := h; exact ⟨a, a', v, b, c, d, e.more m, f.more m⟩
  | ask z => exact z.elim
theorem LateTurn.past {f r} (h : LateTurn X role ρ y sid keep H f r) (m) : PastTurn X role ρ y sid keep H f (r.1, ⟨{ r.2 with more := m }, none⟩) := by
  cases f with
  | fail => exact ⟨h.1, rfl, h.2.more m⟩
  | send S k => obtain ⟨a, v, b, c, d, e, f⟩ := h; exact ⟨a ▸ trivial, v, b, c, d, .inl ⟨rfl, e.more m⟩, f.more m⟩
  | _ => exact h.elim
theorem commit_val : moulin_helped.keygen.COMMIT.val = 23 ∧ moulin_helped.keygen.STORE.val = 28 := by
  unfold moulin_helped.keygen.COMMIT moulin_helped.keygen.STORE; exact ⟨rfl, rfl⟩
/-- The start of the test on the state s, which holds the share x. -/
def starting [moulin_majority.Ext] (s : Whole) (x : committee.Share) : Result Gave := do
  let (test, s1) ← s.test
  let (first, test1) ← moulin_helped.tags.TagTest.start test s1.inner.ch
  let (v, c) ← channel.Channel.send s1.inner.ch first
  ok (.Ok (.Send v), { inner := { s1.inner with ch := c }, testing := some (x, test1) })
/-- A round before the test is a round of the inner state, with the products in place. -/
theorem before_spec (hw : System.Platform.numBits = 64) (ht : s.testing = none) (lt : s.inner.ch.round.val < 28)
    (sp : s.inner.ch.round.val = 23 → Spare s.inner) (inc : Slice U8) (seed) {P : Gave → Prop}
    (h : ∀ p, (s.inner.ch.round.val = 23 → s.inner.ch.is_party ⦃ b => b = true ⦄ → ∀ keep, KeptIs .live s.inner keep → MoreIs { s.inner with more := p } keep) →
      keygen.KeyGen.round (X := X.ext) { s.inner with more := p } inc seed ⦃ z => ∀ m, match z.1 with
        | .Ok (.Done x _) => (letI := X.ext; starting ⟨{ z.2 with more := m }, none⟩ x) ⦃ P ⦄ | _ => P (z.1, ⟨{ z.2 with more := m }, none⟩) ⦄) :
    moulin_helped.keygen.KeyGen.round (X := X.ext) s inc seed ⦃ P ⦄ := by
  let _ := X.ext
  have cv := commit_val
  obtain ⟨s, _⟩ := s
  obtain rfl : _ = none := ht
  unfold moulin_helped.keygen.KeyGen.round moulin_helped.keygen.KeyGen.early
  simp only [core.option.Option.take, Std.uncurry_apply_pair]
  rw [if_pos (by scalar_tac)]
  refine spec_bind (Pₘ := fun p => s.ch.round.val = 23 → s.ch.is_party ⦃ b => b = true ⦄ → ∀ keep, KeptIs .live s keep → MoreIs { s with more := p } keep) ?_
    fun p hp => spec_bind (h p hp) ?_
  · split
    swap
    · exact (spec_ok _).2 fun a => absurd a (by scalar_tac)
    obtain ⟨b, eb, hb⟩ := sp (by scalar_tac)
    rw [eb, bind_tc_ok]
    split
    swap
    · exact (spec_ok _).2 fun _ a => absurd ((spec_ok _).1 a) ‹_›
    obtain ⟨k0, h0⟩ := hb ‹_›
    obtain ⟨p, ep, -⟩ := spec_imp_exists (more_spec (s := ⟨s, none⟩) hw h0)
    simp only [Moulin.secret_deref, bind_tc_ok]
    show moreFor ⟨s, none⟩ ⦃ _ ⦄
    rw [ep]
    exact (spec_ok _).2 fun _ _ k hk => by have := more_spec (s := ⟨s, none⟩) hw hk; rwa [ep, spec_ok] at this
  · rintro ⟨(v | ⟨x, v⟩) | a, kg⟩ u <;> simp only [Std.uncurry_apply_pair, deal_none, try_ok, try_err, try_back, Moulin.secret_new, core.mem.drop, bind_tc_ok]
    exacts [(spec_ok _).2 (u _), u _, (spec_ok _).2 (u _)]
theorem EarlyAt.spare {s : keygen.KeyGen} {k} (h : EarlyAt X role kem C ρ y s H k) (hn : s.ch.round.val = 23) : Spare s := by
  have := h.ch.round; have := h.start
  cases h.stage with
  | lock r out _ hK => exact .of h.ch h.runs hK.1
  | «show» _ _ _ _ _ _ P => have := P.counts; omega
  | _ => omega
theorem party_true {e c} (hc : ChannelIs .live e 0 c H) : c.is_party ⦃ b => b = true ⦄ := spec_mono hc.is_party fun _ e => e
/-- A round up to the commit point. -/
theorem whole_early (K : Checks X role C) {k} (ht : s.testing = none) (h : EarlyAt X role kem C ρ y s.inner H k) (w : Waiting' X role s.inner H)
    (inc : Slice U8) (seed : Array U8 64#usize) {x} (p : Passes X role H (unframe (bytes inc.val)) x) (o : Host)
    (ho : role = .live → o.seed = kem ∧ o.source X = X.gOf "source" [bytes seed.val, [], le 8 3]) :
    moulin_helped.keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r => let z := (unframe (bytes inc.val)).1
      EarlyTurn X role kem C ρ y (H.afterAt X o x z) (k (H.landingAt X x z).r (H.landingAt X x z).lst) (r.1, r.2.inner) ∧ r.2.testing = none ⦄ := by
  have rd := h.ch.round; have := h.start; have := h.le
  refine before_spec h.ch.group.sound.wide ht (by omega) h.spare inc seed fun q hq => spec_mono (early_turn K (h.with h.ch q) (w.more q) inc seed p o ho
    fun n r kp hk => by subst r; exact hq (by omega) (party_true h.ch) kp hk.congr) ?_
  rintro ⟨(_ | _) | _, kg⟩ u m
  rotate_right
  iterate 2 exact ⟨u.more m, rfl⟩
  dsimp only at u
  generalize k _ _ = f at u
  cases f with
  | fail => cases u.1
  | send => obtain ⟨-, _, ⟨⟩, -⟩ := u
  | done => obtain ⟨-, -, _, ⟨⟩, -⟩ := u
  | ask z => exact z.elim
theorem in_test {s : keygen.KeyGen} (h : Lately role ρ y sid keep s H) : InTest role 26 H := by
  refine ⟨h.runs, h.attempts, by omega, fun k a b => ?_, ?_, fun r => by subst r; exact h.keyed⟩
  · rw [testersOf, if_pos h.plain.2.1, countOf, if_pos h.plain.2.1, h.task]; interval_cases k <;> rfl
  · rw [Task.testers, if_pos h.plain.2.1]; exact h.party
theorem no_more (t : MoulinHelped.Task G) : Short t fun _ => 0 := fun _ => funext fun _ => by simp [cut]; rfl
/-- A list of the test leaves. -/
theorem send_list {S k m x tt} {s : keygen.KeyGen} (hc : ChannelIs role false 0 s.ch H) (st : H.l.start = 0)
    (hm : Listed X role keep H S m) (hp : Quiet S.step)
    (a : ∀ fs ls, TestAt X role ρ y keep ⟨{ s with ch := { s.ch with fields := fs, listed := ls } }, some (x, tt)⟩
      (H.sending (S.body keep) S.echo S.lists S.spread S.step) k) :
    channel.Channel.send (X := X.ext) s.ch m ⦃ z => PastTurn X role ρ y sid keep H (.send S k) (.Ok (.Send z.1), ⟨{ s with ch := z.2 }, some (x, tt)⟩) ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm
  refine spec_mono ((hc.sending ..).send_spec a2 (fun _ => a3) a1) ?_
  rintro ⟨v, _⟩ ⟨q, rfl⟩
  exact ⟨hp, v, rfl, q, a4, .inr (a ..), ⟨a1, a6⟩, a2, a5, st⟩
/-- A round of the inner state past the commit point. The last of them starts the test. -/
theorem whole_late {k} (ht : s.testing = none) (h : LateAt X role ρ y sid keep s.inner H k) (w : Waiting' X role s.inner H) (inc : Slice U8)
    (seed : Array U8 64#usize) {x} (p : Passes X role H (unframe (bytes inc.val)) x) (o : Host) {lst : Party G → Vals}
    (hl : if role = .follower ∧ H.l.n = 25 then (fit G.point H.l.task.parties H.l.task.f lst).isSome = true
      else lst = (H.landingAt X x (unframe (bytes inc.val)).1).lst) :
    moulin_helped.keygen.KeyGen.round (X := X.ext) s inc seed ⦃ let z := (unframe (bytes inc.val)).1
      PastTurn X role ρ y sid keep (H.afterAt X o x z) (answered X (k (H.landingAt X x z).r lst)) ⦄ := by
  have rd := h.ch.round; have := w.start
  have hn : 23 ≤ H.l.n ∧ H.l.n ≤ 26 := by rcases h.stage with q | q | q | q <;> have := q.1 <;> omega
  obtain ⟨-, -, e3, -, e5, -⟩ := after_link (X := X) (H := H) o x (unframe (bytes inc.val)).1
  refine before_spec h.ch.group.sound.wide ht (by omega) (fun _ => by omega) inc seed fun q _ =>
    spec_mono (late_turn (h.more q) (w.more q) inc seed p o hl) fun z u m => ?_
  dsimp only at u ⊢
  generalize H.afterAt X o x _ = H1 at *
  generalize k _ _ = f at u ⊢
  split_ifs at u with n
  · obtain ⟨rfl, e, u⟩ | ⟨d, key, x, v, rfl, ek, e, hx, l1, d1⟩ := u <;> rw [e]
    · exact ⟨rfl, rfl, u.more m⟩
    have l2 : Lately role ρ y sid keep { z.2 with more := m } H1 := ⟨l1.runs, l1.laid, l1.ch, l1.task, l1.attempts, l1.past, l1.named, l1.committee, l1.kept.congr, l1.keys⟩
    have I := in_test l1
    rw [tagged, tagTest_eq]
    unfold starting
    refine spec_bind (test_spec (s := ⟨{ z.2 with more := m }, none⟩) l2 d1) ?_
    rintro ⟨tt, _⟩ ⟨h0, ex, k1, k2, k3, k4, k5, k6, rfl⟩
    refine spec_bind (test_start (X := X) (of := 0) (x := keyTagged d) (more := 0) l1.ch I (by omega) (no_more _) h0) fun ⟨ms, t1⟩ ⟨a, b, _⟩ =>
      spec_bind (send_list (s := { z.2 with more := m, extra := ex, tied := k1, gram := k2, bits := k3, masks := k4, masks_q := k5, own := k6 }) (sid := sid) l1.ch (by omega) a trivial fun fs ls =>
        ⟨d, key, x, t1, 1, [], rfl, by omega, (by omega : H1.l.n = _), l1.task, I.sending .., (l1.ch.fields fs ls).sending .., rfl, hx, ek, b, rfl⟩)
        fun ⟨v', c⟩ q => (spec_ok _).2 q
  · obtain ⟨(_ | _) | _, kg⟩ := z
    rotate_right
    iterate 2 exact u.past m
    generalize answered X f = f' at u
    cases f' with
    | fail => cases u.1
    | send => obtain ⟨-, _, ⟨⟩, -⟩ := u
    | _ => exact u.elim
theorem PastAt.facts {k} (h : PastAt X role ρ y sid keep s H k) : ChannelIs role false 0 s.inner.ch H ∧ H.l.task = .keygen ρ ∧ 23 ≤ H.l.n ∧ H.l.n ≤ 30 := by
  obtain ⟨-, h⟩ | ⟨_, _, _, _, _, _, -, a, b, c, -, d, -⟩ := h
  · exact ⟨h.ch, h.task, by rcases h.stage with q | q | q | q <;> have := q.1 <;> omega⟩
  · exact ⟨d, c, by omega⟩
/-- A round of the test. -/
theorem whole_test {k} (h : TestAt X role ρ y keep s H k) (w : Waiting' X role s.inner H) (inc : Slice U8) (seed : Array U8 64#usize) {x}
    (p : Passes X role H (unframe (bytes inc.val)) x) (o : Host) :
    moulin_helped.keygen.KeyGen.round (X := X.ext) s inc seed ⦃ let z := (unframe (bytes inc.val)).1
      PastTurn X role ρ y sid keep (H.afterAt X o x z) (answered X (k (H.landingAt X x z).r (H.landingAt X x z).r.list)) ⦄ := by
  obtain ⟨d, key, sx, tt, j, z, et, hj, hn, ht, I, hc, -, hx, ek, T, rfl⟩ := h
  obtain ⟨s, _⟩ := s
  obtain rfl : _ = some _ := et
  have L := hc.take_spec w.flies w.waits (by omega) inc
  generalize unframe (bytes inc.val) = u at p L ⊢
  obtain ⟨u, u'⟩ := u
  unfold moulin_helped.keygen.KeyGen.round
  simp only [core.option.Option.take, Std.uncurry_apply_pair]
  refine spec_bind L ?_
  rintro ⟨r, c⟩ ⟨Tk, cl, -⟩
  obtain ⟨ld, rfl, hd, hc1⟩ := takes_of Tk I.runs p
  have hc' : ChannelIs role false 0 c _ := hc1.afterAt (by omega) o
  have a := after_of (X := X) (H := H) (by omega) o x u
  have st : (H.afterAt X o x u).l.start = 0 := (after_link (X := X) (H := H) o x u).2.2.2.2.1.trans w.start
  have I1 := I.after (X := X) (by omega) o x u
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
  refine spec_bind (test_turn (of := 0) (x := keyTagged d) (more := 0) (storing H.l.task.parties key (keyTagged d)) I hn hj (no_more _) hd hc' T) ?_
  rintro ⟨r1, t1⟩ ⟨p1, p2, q⟩
  have hx1 : MadeShare X role y (H.afterAt X o x u) key sx := by simpa only [MadeShare, storedAt, a.party, a.keys] using hx
  generalize H.afterAt X o x u = H1 at *
  have rd := hc'.round; have := a.n
  obtain ⟨e, rfl⟩ | ⟨j4, e, rfl⟩ | ⟨lt, m, z', e, rfl, hm, T1⟩ := q <;> erw [e] <;>
    simp only [Std.uncurry_apply_pair, try_ok, try_err, try_back, bind_tc_ok, Tags.held_spec]
  · exact (spec_ok _).2 ⟨rfl, rfl, cl, fun u => by change c.round.val = 23 at u; omega⟩
  · rw [← a.t] at ek ⊢
    have nw : H1.l.task.receivers = ∅ := by rw [a.t, ht]; rfl
    let H' := H1.sending {} H1.l.task.parties false false .other
    have hf := (fields_at (l := H'.l) (a.t.trans ht) I1.attempts).2.2.2.2 (show H1.l.n = 31 by omega)
    have se : H'.l.party ∈ H'.l.task.partyList := mem_olds.2 (by have := I1.party; rwa [Task.testers, if_pos nw] at this)
    refine spec_bind (Tags.stored_spec (l := H'.l) hc'.group rfl) ?_
    rintro m ⟨fc, en, m1, m2, e0, hfc⟩
    rw [testersOf, if_pos (show H'.l.task.receivers = ∅ from nw)] at hfc
    have hm : MessageIs X role H' {} m := ⟨by rw [FieldsAre, m1, hf]; exact .cons hfc .nil, by
      rw [m2, hf]; exact .cons (fun _ _ => by rw [e0]; show _ = MoulinHelped.pack (Field.entry _ _ _) _; rw [echo_entry]; rfl) .nil⟩
    have fl : Flies role H' := ⟨roundOk_session hc'.group.sound I1.attempts (.inl nw), fun r _ => ⟨by show H1.l.n ≠ 0; omega, I1.keyed r⟩, fun f g _ i hi => by
      obtain rfl := List.mem_singleton.1 (hf ▸ g); exact mem_olds.1 (List.mem_filter.1 hi).1, fun _ _ _ g => by simp [hf] at g⟩
    refine spec_bind ((hc'.sending ..).send_spec fl (fun _ => sized_of_values (H := H') (by simp [hf])) hm) ?_
    rintro ⟨v, _⟩ ⟨q, rfl⟩
    have vw := hc'.view (by omega)
    refine (spec_ok _).2 ⟨rfl, ek, _, v, rfl, vw ▸ hx1.1 c.view, fun r => ?_, q, show ¬ H'.IsLast by simp [Here.IsLast, hf, se], (hc'.fields ..).sending ..,
      ⟨⟨hm, hf ▸ List.cons_ne_nil _ _⟩, fl, fun _ => back_of_quiet X rfl, st⟩, rfl, by omega⟩
    have b := (T.brings (by simp [r])).choose_spec.1.held
    have := hx1.2 r c.view t1.p.held t1.q.held _ (p1 ▸ b.1) (p2 ▸ b.2) (funext fun k => by simp only [keyTagged, cut]; split_ifs <;> rfl)
    rwa [vw] at this
  · rw [← a.t, ← a.party] at hm ⊢
    rw [← a.t] at ek T1
    exact spec_bind (send_list (s := { s with ch := c }) (sid := sid) hc' st hm trivial fun fs ls =>
      ⟨d, key, sx, t1, j + 1, z', rfl, by omega, (by omega : H1.l.n = _), a.t.trans ht, I1.sending .., (hc'.fields fs ls).sending .., rfl, hx1, ek, T1, rfl⟩)
      fun ⟨v', c⟩ q => (spec_ok _).2 q
end Refine.Helped.Key
