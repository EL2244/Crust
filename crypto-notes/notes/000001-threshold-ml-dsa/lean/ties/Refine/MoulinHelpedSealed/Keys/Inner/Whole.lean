import Refine.MoulinHelpedSealed.Keys.Inner.Late
open Common MoulinMajority MoulinHelped
/-! # One round of sealed key generation with the products, the tag test and the store -/
noncomputable section
namespace Refine.Helped.ShutKey
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Key Refine.Helped.Tags
open Refine.Helped.Shut hiding bare Place InnerAt Shown Goes' InnerClaim Inner Turned EarlyGoes
variable {G : Setup} {X : Tables} {kem : Dig} {ρ : ℕ} {y v : Bytes} {e : Bool} {H : Here G} {sid : Dig} {keep : OutputShares} {x : Cut G}

theorem EarlyIn.more {s k} (h : EarlyIn X kem ρ y s H k) (m) : EarlyIn X kem ρ y { s with more := m } H k :=
  let ⟨w, c, C, a, K, q⟩ := h; ⟨w.more m, c, C, a, K, q.with q.ch m⟩
theorem LateIn.more {s k} (h : LateIn X ρ y sid keep s H k) (m) : LateIn X ρ y sid keep { s with more := m } H k := ⟨h.1.more m, h.2.more m⟩
theorem LateIn.inner {s k} (h : LateIn X ρ y sid keep s H k) : InnerAt X kem ρ y ⟨s, none⟩ H (.late sid keep k) := ⟨h.1, h.2.named, .inl ⟨rfl, h.2⟩⟩
theorem EarlyIn'.whole {f r} (h : EarlyIn' X kem ρ y H f r) (m) : EarlyGoes' X kem ρ y H f (r.1, ⟨{ r.2 with more := m }, none⟩) := by
  cases f with
  | fail => exact ⟨h, rfl⟩
  | send S k => obtain ⟨a, v, b, c, d, e⟩ := h; exact ⟨a, v, b, c, d, rfl, e.more m⟩
  | done κ => obtain ⟨v, b, c, d, e⟩ := h; exact ⟨v, b, c, d, (e.more m).inner⟩
  | ask z => exact z.elim
theorem LateIn'.whole {f r} (h : LateIn' X ρ y sid keep H f r) (m) : LateGoes' X kem ρ y sid keep H f (r.1, ⟨{ r.2 with more := m }, none⟩) := by
  cases f with
  | fail => exact ⟨h, rfl⟩
  | send S k => obtain ⟨a, v, b, c, d, e⟩ := h; exact ⟨a ▸ trivial, v, b, c, d, (e.more m).inner⟩
  | _ => exact h.elim
theorem EarlyIn.spare {s k} (h : EarlyIn X kem ρ y s H k) (hn : s.ch.round.val = 23) : Spare s := by
  obtain ⟨-, -, C, a, -, q⟩ := h
  obtain ⟨b, eb, u⟩ := q.spare hn
  exact ⟨b, eb, fun v => (u v).imp fun _ k => k.congr⟩
variable {s : Whole}
/-- A round up to the commit point. -/
theorem whole_early' {k} (h : InnerAt X kem ρ y s H (.early k)) (ht : s.inner.ch.tail.val ≠ []) (inc : Slice U8) (seed : Array U8 64#usize)
    (p : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .ok x) : moulin_helped.keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r =>
      Goes' X kem ρ y H (_root_.Rust.fixed 64 seed.val) x (unframe (bytes inc.val)).1 (bytes s.inner.ch.tail.val) r (.early k) ⦄ := by
  obtain ⟨t0, h⟩ := h
  have rd : s.inner.ch.round.val + _ = _ := h.2.1.round
  have := h.1.start
  have : H.l.n ≤ 22 := let ⟨_, _, _, q⟩ := h.2.2; q.le
  refine before_spec h.2.1.group.sound.wide t0 (by omega) h.spare inc seed fun q hq => spec_mono (early_round (h.more q) ht inc seed p
    fun n kp hk => hq (by omega) (party_true (c := bareCh s.inner.ch) h.2.1) kp hk.congr) ?_
  rintro ⟨(_ | _) | _, kg⟩ u m
  rotate_right
  iterate 2 exact u.whole m
  dsimp only at u
  generalize k _ _ = f at u
  cases f with
  | fail => cases u
  | send => obtain ⟨-, _, ⟨⟩, -⟩ := u
  | done => obtain ⟨_, ⟨⟩, -⟩ := u
  | ask z => exact z.elim
theorem test_put (s : Whole) (a T b) : moulin_helped.keygen.KeyGen.test { s with inner := put s.inner a T b } =
    (fun z => (z.1, { z.2 with inner := put z.2.inner a T b })) <$> moulin_helped.keygen.KeyGen.test s := by
  unfold moulin_helped.keygen.KeyGen.test
  simp only [forget_eq, bind_tc_ok]
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_)
theorem test_shut {d} (h : Key.Lately .live ρ y sid keep (bare s.inner) H) (hd : SumsAre s.inner d) : s.test ⦃ r =>
    TagIs H.l.task (Role.live ≠ .follower) r.1 6 (keyTagged d keep) (keep .tagTest) (skip (4253, 2597) d) (fun _ => 0) 0 [] ∧
      ∃ e k1 k2 k3 k4 k5 k6, r.2 = { s with inner := { s.inner with extra := e, tied := k1, gram := k2, bits := k3, masks := k4, masks_q := k5, own := k6 } } ⦄ := by
  obtain ⟨⟨tt, _⟩, e, h0, ex, k1, k2, k3, k4, k5, k6, rfl⟩ := spec_imp_exists (test_spec (s := { s with inner := bare s.inner }) h hd)
  have := test_put { s with inner := bare s.inner } s.inner.ch.view s.inner.ch.tail s.inner.task.sealed
  rw [e, map_ok] at this
  rw [show s.test = _ from this]
  exact (spec_ok _).2 ⟨h0, ex, k1, k2, k3, k4, k5, k6, rfl⟩
/-- A list of the test leaves. -/
theorem send_list' {S k m z tt} {s : keygen.KeyGen} (hc : ChannelIs .live false 0 (bareCh s.ch) H) (st : H.l.start = 0)
    (hm : Listed X .live keep H S m) (hp : Quiet S.step) (sd : H.l.sid = List.ofFn sid)
    (a : ∀ fs ls, TestAt X .live ρ y keep ⟨{ bare s with ch := { bareCh s.ch with fields := fs, listed := ls } }, some (z, tt)⟩
      (H.sending (S.body keep) S.echo S.lists S.spread S.step) k) :
    channel.Channel.send (X := X.ext) s.ch m ⦃ r => LateGoes' X kem ρ y sid keep H (.send S k) (.Ok (.Send r.1), ⟨{ s with ch := r.2 }, some (z, tt)⟩) ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm
  have f : Key.Staged X .live (H.sending (S.body keep) S.echo S.lists S.spread S.step) := ⟨a2, a3, a4, a5, a6⟩
  refine spec_mono (send_shut (hc.sending ..) a1 f) fun ⟨v, c⟩ ⟨u1, u2⟩ => ⟨hp, v, rfl, u1, a3, waiting_of (s := s) a1 f st u2, sd, .inr ?_⟩
  show TestAt X .live ρ y keep ⟨{ bare s with ch := bareCh c }, some (z, tt)⟩ _ k
  rw [u2]; exact a ..
/-- A round of the session inside past the commit point. The last of them starts the test. -/
theorem whole_late' {k} (t0 : s.testing = none) (h : LateIn X ρ y sid keep s.inner H k) (ht : s.inner.ch.tail.val ≠ []) (inc : Slice U8) (seed : Array U8 64#usize)
    (p : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .ok x) (u : Dig) : moulin_helped.keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r =>
      Goes' X kem ρ y H u x (unframe (bytes inc.val)).1 (bytes s.inner.ch.tail.val) r (.late sid keep k) ⦄ := by
  have rd : s.inner.ch.round.val + _ = _ := h.2.ch.round
  have := h.1.start
  have hn : 23 ≤ H.l.n ∧ H.l.n ≤ 26 := by rcases h.2.stage with q | q | q | q <;> have := q.1 <;> omega
  obtain ⟨-, -, e3, -, e5, -⟩ := after_link (X := X) (H := H) (host kem u) x (unframe (bytes inc.val)).1
  refine before_spec h.2.ch.group.sound.wide t0 (by omega) (fun _ => by omega) inc seed fun q _ =>
    spec_mono (late_round (h.more q) ht inc seed p kem u) fun z w m => ?_
  simp only [Goes'] at w ⊢
  have e3' : (keyAfter X H kem u x (unframe (bytes inc.val)).1 (bytes s.inner.ch.tail.val)).l.n = H.l.n + 1 := e3
  have e5' : (keyAfter X H kem u x (unframe (bytes inc.val)).1 (bytes s.inner.ch.tail.val)).l.start = H.l.start := e5
  generalize keyAfter X H kem u x _ _ = H1 at *
  generalize k _ _ = f at w ⊢
  split_ifs at w with n
  · obtain ⟨rfl, e⟩ | ⟨d, key, x, v, rfl, ek, e, hx, l1, d1⟩ := w <;> rw [e]
    · exact ⟨rfl, rfl⟩
    have l2 : Key.Lately .live ρ y sid keep (bare { z.2 with more := m }) H1 :=
      ⟨l1.runs, l1.laid, l1.ch, l1.task, l1.attempts, l1.past, l1.named, l1.committee, l1.kept.congr, l1.keys⟩
    have I := in_test l1
    rw [Key.tagged, tagTest_eq]
    unfold starting
    refine spec_bind (test_shut (s := ⟨{ z.2 with more := m }, none⟩) l2 d1) ?_
    rintro ⟨tt, _⟩ ⟨h0, ex, k1, k2, k3, k4, k5, k6, rfl⟩
    refine spec_bind (test_start (X := X) (of := 0) (x := keyTagged d) (more := 0) (c := bareCh z.2.ch) l1.ch I (by omega) (no_more _) h0) fun ⟨ms, t1⟩ ⟨a, b, _⟩ =>
      spec_bind (send_list' (kem := kem) (s := { z.2 with more := m, extra := ex, tied := k1, gram := k2, bits := k3, masks := k4, masks_q := k5, own := k6 }) (sid := sid)
        l1.ch (by omega) a trivial l1.named fun fs ls =>
        ⟨d, key, x, t1, 1, [], rfl, by omega, (by omega : H1.l.n = _), l1.task, I.sending .., (l1.ch.fields fs ls).sending .., rfl, hx, ek, b, rfl⟩)
        fun ⟨v', c⟩ q => (spec_ok _).2 q
  · obtain ⟨(_ | _) | _, kg⟩ := z
    rotate_right
    iterate 2 exact w.whole m
    generalize answered X f = f' at w
    cases f' with
    | fail => cases w
    | send => obtain ⟨-, _, ⟨⟩, -⟩ := w
    | _ => exact w.elim
theorem take_shut {ch} (hc : ChannelIs .live e 0 (bareCh ch) H) (fl : Flies .live H) (w : Waits X .live (bareCh ch) H) (n0 : H.l.n ≠ 0) (ht : ch.tail.val ≠ []) (y : Slice U8) :
    channel.Channel.take (X := X.ext) ch y ⦃ z => Closed z.2 ∧ z.2.tail = ch.tail ∧
      Takes X .live H (unframe (bytes y.val)) (Landed X e H (unframe (bytes y.val)).1 (bytes ch.tail.val) z.2) z.1 ⦄ := by
  obtain ⟨⟨r, c₀⟩, e0, T, cl, -⟩ := spec_imp_exists (hc.take_spec fl w n0 y)
  exact takes_shut hc ht T cl (fun x q => by rw [if_neg n0]; exact hc.view n0) (take_two e0)
theorem listed_rehash {S m} (h : Listed X .live keep H S m) (v : Bytes) : Listed X .live keep (rehash H v) S m :=
  let ⟨a1, a2, a3, a4, a5, a6⟩ := h; ⟨message_rehash a1 v, flies_rehash a2 v, a3, a4, a5, a6⟩
/-- A round of the test. -/
theorem whole_test' {k} (h : TestAt X .live ρ y keep { s with inner := bare s.inner } H k) (w : Waiting' X .live (bare s.inner) H) (sd : H.l.sid = List.ofFn sid)
    (ht : s.inner.ch.tail.val ≠ []) (inc : Slice U8) (seed : Array U8 64#usize)
    (p : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .ok x) (u₀ : Dig) : moulin_helped.keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r =>
      Goes' X kem ρ y H u₀ x (unframe (bytes inc.val)).1 (bytes s.inner.ch.tail.val) r (.late sid keep k) ⦄ := by
  obtain ⟨d, key, sx, tt, j, z, et, hj, hn, tk, I, hc, sp, hx, ek, T, rfl⟩ := h
  obtain ⟨s, _⟩ := s
  obtain rfl : _ = some _ := et
  have L := take_shut (ch := s.ch) hc w.flies w.waits (by omega) ht inc
  simp only [Takes, p] at L
  simp only [Goes', keyAfter]
  rw [show (H.landingAt X x _).lst = (H.landingAt X x _).r.list from if_neg (by simp [sp])]
  generalize host kem u₀ = o
  generalize unframe (bytes inc.val) = u at p L ⊢
  obtain ⟨u, u'⟩ := u
  unfold moulin_helped.keygen.KeyGen.round
  simp only [core.option.Option.take, Std.uncurry_apply_pair]
  refine spec_bind L ?_
  rintro ⟨r, c⟩ ⟨cl, -, ld, rfl, hd, ⟨a₀, hc1⟩, ev⟩
  rw [← ev]
  have hc₀ : ChannelIs .live false 0 (viewCh c a₀) _ := hc1.afterAt (by omega) o
  have a := after_of (X := X) (H := H) (by omega) o x u
  have st : (H.afterAt X o x u).l.start = 0 := (after_link (X := X) (H := H) o x u).2.2.2.2.1.trans w.start
  have sd1 : (H.afterAt X o x u).l.sid = List.ofFn sid := a.rid.trans sd
  have I₀ := I.after (X := X) (by omega) o x u
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
  refine spec_bind (test_turn (of := 0) (x := keyTagged d) (more := 0) (c := viewCh c a₀) (storing H.l.task.parties key (keyTagged d)) I hn hj (no_more _) hd hc₀ T) ?_
  rintro ⟨r1, t1⟩ ⟨p1, p2, q⟩
  have hx₀ : MadeShare X .live y (H.afterAt X o x u) key sx := by simpa only [MadeShare, storedAt, a.party, a.keys] using hx
  have at' := a.t; have ap := a.party; have an := a.n
  generalize H.afterAt X o x u = H₀ at *
  have hc' : ChannelIs .live false 0 (bareCh c) (rehash H₀ (bytes c.view.val)) := ChannelIs.rehash hc₀ rfl
  have I1 : InTest .live 26 (rehash H₀ (bytes c.view.val)) := ⟨I₀.runs, I₀.attempts, I₀.late, I₀.lists, I₀.party, I₀.keyed⟩
  have hx1 : MadeShare X .live y (rehash H₀ (bytes c.view.val)) key sx := hx₀
  have q1 : let H1 := rehash H₀ (bytes c.view.val); let R := (H.landingAt X x u).r
      let f := testRest H.l.task H.l.party 0 6 (keyTagged d) (skip (4253, 2597) d) 0 (storing H.l.task.parties key (keyTagged d)) (4 - j) z R R.list
      (f = .fail ∧ r1 = .Err (faultOf H1.why)) ∨ (j = 4 ∧ f = storing H.l.task.parties key (keyTagged d) ∧ r1 = .Ok none) ∨
        j < 4 ∧ ∃ m z', f = .send (listAt H.l.task H.l.party 0 6 (keyTagged d) (skip (4253, 2597) d) 0 (j + 1) z')
          (testRest H.l.task H.l.party 0 6 (keyTagged d) (skip (4253, 2597) d) 0 (storing H.l.task.parties key (keyTagged d)) (4 - (j + 1)) z') ∧
          r1 = .Ok (some m) ∧ Listed X .live keep H1 (listAt H.l.task H.l.party 0 6 (keyTagged d) (skip (4253, 2597) d) 0 (j + 1) z') m ∧
          TagIs H.l.task (Role.live ≠ .follower) t1 6 (keyTagged d keep) (keep .tagTest) (skip (4253, 2597) d) (fun _ => 0) (j + 1) z' :=
    q.imp (fun g => g) (Or.imp id fun g => ⟨g.1, g.2.imp fun _ g => g.imp fun _ g => ⟨g.1, g.2.1, listed_rehash g.2.2.1 _, g.2.2.2⟩⟩)
  have at1 : (rehash H₀ (bytes c.view.val)).l.task = H.l.task := at'
  have ap1 : (rehash H₀ (bytes c.view.val)).l.party = H.l.party := ap
  have an1 : (rehash H₀ (bytes c.view.val)).l.n = H.l.n + 1 := an
  have st1 : (rehash H₀ (bytes c.view.val)).l.start = 0 := st
  have sd2 : (rehash H₀ (bytes c.view.val)).l.sid = List.ofFn sid := sd1
  have vw : bytes c.view.val = (rehash H₀ (bytes c.view.val)).l.digest := rfl
  clear q
  generalize rehash H₀ (bytes c.view.val) = H1 at *
  obtain ⟨e, rfl⟩ | ⟨j4, e, rfl⟩ | ⟨lt, m, z', e, rfl, hm, T1⟩ := q1 <;> erw [e] <;>
    simp only [Std.uncurry_apply_pair, try_ok, try_err, try_back, bind_tc_ok, Tags.held_spec]
  · exact (spec_ok _).2 ⟨rfl, rfl⟩
  · rw [← at1] at ek ⊢
    have nw : H1.l.task.receivers = ∅ := by rw [at1, tk]; rfl
    let H' := H1.sending {} H1.l.task.parties false false .other
    have hf := (fields_at (l := H'.l) (at1.trans tk) I1.attempts).2.2.2.2 (show H1.l.n = 31 by omega)
    have se : H'.l.party ∈ H'.l.task.partyList := mem_olds.2 (by have := I1.party; rwa [Task.testers, if_pos nw] at this)
    refine spec_bind (Tags.stored_spec (ch := c) (l := H'.l) hc'.group rfl) ?_
    rintro m ⟨fc, en, m1, m2, e0, hfc⟩
    rw [testersOf, if_pos (show H'.l.task.receivers = ∅ from nw)] at hfc
    have hm : MessageIs X .live H' {} m := ⟨by rw [FieldsAre, m1, hf]; exact .cons hfc .nil, by
      rw [m2, hf]; exact .cons (fun _ _ => by rw [e0]; show _ = MoulinHelped.pack (Field.entry _ _ _) _; rw [echo_entry]; rfl) .nil⟩
    have fl : Flies .live H' := ⟨roundOk_session hc'.group.sound I1.attempts (.inl nw), fun r _ => ⟨by show H1.l.n ≠ 0; omega, I1.keyed r⟩, fun f g _ i hi => by
      obtain rfl := List.mem_singleton.1 (hf ▸ g); exact mem_olds.1 (List.mem_filter.1 hi).1, fun _ _ _ g => by simp [hf] at g⟩
    have f : Key.Staged X .live H' := ⟨fl, sized_of_values (H := H') (by simp [hf]), show ¬ H'.IsLast by simp [Here.IsLast, hf, se],
      fun _ => back_of_quiet X rfl, hf ▸ List.cons_ne_nil _ _⟩
    refine spec_bind (send_shut (hc'.sending ..) hm f) fun ⟨v, c2⟩ ⟨u1, u2⟩ => ?_
    refine (spec_ok _).2 ⟨rfl, by rw [← show H1.l.task.committee = ρ by rw [at1, tk]; rfl]; exact ek, _, v, rfl, ?_, u1, f.sized, rfl,
      waiting_of (s := { s with ch := c }) hm f st1 u2, ?_, (show H1.l.n = 31 by omega), at1.trans tk, I1.attempts⟩
    · have b := (T.brings (by simp)).choose_spec.1.held
      have := hx1.2 rfl c.view t1.p.held t1.q.held _ (p1 ▸ b.1) (p2 ▸ b.2) (funext fun k => by simp only [keyTagged, cut]; split_ifs <;> rfl)
      rwa [vw] at this
    · show ChannelIs _ _ _ (bareCh c2) _
      rw [u2]; exact (hc'.fields ..).sending ..
  · rw [← at1, ← ap1] at hm ⊢
    rw [← at1] at ek T1
    exact spec_bind (send_list' (kem := kem) (s := { s with ch := c }) (sid := sid) hc' st1 hm trivial sd2 fun fs ls =>
      ⟨d, key, sx, t1, j + 1, z', rfl, by omega, (by omega : H1.l.n = _), at1.trans tk, I1.sending .., (hc'.fields fs ls).sending .., rfl, hx1, ek, T1, rfl⟩)
      fun ⟨v', c⟩ q => (spec_ok _).2 q
end Refine.Helped.ShutKey
