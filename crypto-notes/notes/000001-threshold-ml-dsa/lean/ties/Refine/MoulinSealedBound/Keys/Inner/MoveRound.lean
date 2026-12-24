import Refine.MoulinSealedBound.Keys.Inner.MoveWent
import Refine.MoulinSealedBound.Keys.Inner.Greet
import Refine.MoulinSealedBound.Inner.Land
import Refine.MoulinSealedBound.Inner.First
open Common MoulinMajority
/-! # The inner resharing meets its claim -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Moulin.ShutMove
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Reshare
open Refine.Moulin.Shut (bareCh viewCh rehash shutView)
open Refine.Moulin.ShutKey (host keyAfter greeting)
variable {G : Setup} {X : Tables} {p : Fixed G} {s : reshare.Reshare} {H : Here G} {y : Pos G} {q : List Bytes} {early : Bool} {ch : channel.Channel}

/-! ## Other parts of the task -/
theorem field_parts {l : Link G} {c f} (h : FieldIs l c f) (q) : FieldIs { l with parts := q } c f := ⟨h.route, h.called, h.senders, h.entry, h.targets, h.given⟩
theorem round_parts {l : Link G} (h : RoundOk l) (q) : RoundOk { l with parts := q } := ⟨h.sound, h.few, h.nodup, h.senders, h.targets, h.once, h.small, h.spread, h.rounds⟩
theorem flies_parts (h : Flies .live H) (q) : Flies .live (reparts H q) := ⟨round_parts h.ok q, h.keyed, h.echoes, h.spread⟩
theorem message_parts {b m} (h : MessageIs X .live H b m) (q) : MessageIs X .live (reparts H q) b m := ⟨h.fields.imp fun _ _ f => field_parts f q, h.entries⟩
theorem channel_parts (h : ChannelIs .live early 0 ch H) (q) : ChannelIs .live early 0 ch (reparts H q) := h.congr rfl rfl rfl rfl rfl rfl rfl fun _ => rfl
theorem landed_parts {d x common} (h : LandedIs .live H.l d x common) (q) : LandedIs .live (reparts H q).l d x common :=
  ⟨round_parts h.ok q, h.fields.imp fun _ _ f => field_parts f q, h.shared, h.cut, h.short, h.bare⟩
theorem after_parts (hn : H.l.n ≠ 0) (o x common) : (reparts H q).afterAt X o x common = reparts (H.afterAt X o x common) q ∧
    (reparts H q).landingAt X x common = H.landingAt X x common := by
  obtain ⟨⟨_⟩⟩ := H
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ⟨rfl, rfl⟩
theorem shown (h : InnerAt X p s H y) : Shown X p s H y := by
  obtain ⟨t, q, h, -⟩ := h
  have W := h.waiting.1
  refine ⟨W.base.t, channel_parts W.base.ch H.l.parts, flies_parts W.flies H.l.parts, W.back, W.base.plain, W.spread, fun e => W.waits.2 ?_,
    fun n => ⟨W.base.named rfl n, W.base.keyed rfl n⟩, ?_⟩
  · have := W.waits.1.fields.length_eq
    rw [show (bare t s).ch.fields.val = [] from e] at this
    exact List.length_eq_zero_iff.1 this.symm
  · cases h <;> rename_i n <;> simp_all [reparts]
theorem listed (h : InnerAt X p s H y) (tail) : InnerAt X p { s with ch := { s.ch with tail := tail } } H y := h

/-! ## The tests of a reply -/
/-- What the channel gives on the reply u. -/
def Lands (X : Tables) (s : reshare.Reshare) (H : Here G) (u : Bytes × Bytes) (r : core.result.Result wire.Landed Abort × reshare.Reshare) : Prop :=
  ∃ c, r.2 = { s with ch := c } ∧ Closed c ∧ match H.testAt X u.1 u.2 with
    | .error (a, w) => ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
    | .ok x => ∃ d, r.1 = .Ok d ∧ LandedIs .live H.l d x u.1 ∧ ChannelIs .live (decide (H.l.n = 1)) 0 (bareCh c)
        (rehash { H with l := H.linkAt X x u.1 } (shutView X H x u.1 (bytes s.ch.tail.val)))
theorem land_shut (h : InnerAt X p s H y) (ht : s.ch.tail.val ≠ []) (inc : Slice U8) :
    reshare.Reshare.land (X := X.ext) s inc ⦃ Lands X s H (unframe (bytes inc.val)) ⦄ := by
  have S := shown h
  obtain ⟨t, q, a, first⟩ := h
  have W := a.waiting.1
  have wt : Waits X .live (bareCh s.ch) H := ⟨message_parts W.waits.1 H.l.parts, W.waits.2⟩
  have rd : s.ch.round.val = H.l.n + 1 := W.base.round
  have hc := S.ch
  obtain ⟨⟨r, c⟩, et, T, rfl⟩ := spec_imp_exists (Shut.test_shut hc S.flies wt inc)
  dsimp only [Takes] at T
  unfold Lands reshare.Reshare.land
  generalize unframe (bytes inc.val) = u at T ⊢
  cases e : H.testAt X u.1 u.2 with
  | error w =>
    obtain ⟨a, w⟩ := w
    simp only [e] at T
    obtain ⟨b, rfl, T⟩ := T
    split
    · unfold channel.Channel.open
      simp only [et, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, err_residual]
      exact (spec_ok _).2 ⟨_, rfl, rfl, b, rfl, T⟩
    · simp only [Shut.take_err et, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, b, rfl, T⟩
  | ok x =>
    simp only [e] at T
    obtain ⟨d, rfl, D, -⟩ := T
    by_cases n : H.l.n = 0
    · have f0 : H.l.fields[(0#usize).val]? = some .nonces := by
        rw [← (first_flies .live hc.group.sound n S.plain.2).2, List.head?_eq_getElem?]; rfl
      have m := List.mem_of_getElem? f0
      obtain ⟨pv, cx, -⟩ := D.cut
      rw [if_pos (UScalar.eq_of_val_eq (by rw [rd, n]; rfl))]
      unfold channel.Channel.open
      simp only [et, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_assoc_eq]
      refine spec_bind (D.at_spec (List.getElem?_eq_some_iff.1 f0).1) fun z hz =>
        spec_bind (Shut.session_nine (X := X) (first n).2.1 (first n).2.2 z (hz.trans (listed_slice D.ok cx f0 rfl)) fun b hb => ?_) fun a ha =>
        spec_bind D.all_spec fun s1 hs1 => spec_bind (Shut.chained_shut (X := X) a s1 (by rwa [deref_val])) fun v hv => ?_
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
        exact bytes_size D.ok cx m rfl hj
      have ea : bytes a.val = H.ridAt X x := by rw [ha, Here.ridAt, if_pos n]; rfl
      exact (spec_ok _).2 ⟨_, rfl, rfl, d, rfl, D, hc.group, hc.member, hc.me, fun _ => ea, fun _ => by
        show bytes v.val = shutView ..
        rw [hv, ea, hs1, deref_val, shutView, if_pos n], by show 2 + H.l.start = H.l.n + 1 + 1 + 0; have := S.plain.1; omega,
        hc.small, hc.keys, hc.own, hc.runs, hc.erased, rfl⟩
    · obtain ⟨a', k, e1, -, c1⟩ := Shut.take_shut hc n (by have : H.l.n < 7 := a.waiting.2; omega) ht et D.all_spec
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, -⟩ := Shut.shut_facts (X := X) (secret := []) (x := x) (common := u.1) (tail := bytes s.ch.tail.val) n
      rw [if_neg fun e => n (by rw [e] at rd; simpa using rd.symm)]
      simp only [e1, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, d, rfl, D, (c1 x []).congr f1.symm f2.symm f3.symm (((if_neg n : H.ridAt X x = _)).trans f4.symm)
        ((show shutView .. = _ by rw [shutView, if_neg n]).trans f8.symm) f5.symm f6.symm fun _ => f7.symm⟩

/-! ## The round -/
theorem late_of {t keep f} {r : Reshare.Out} (hn : H.l.n ≠ 0) (h : WentLate X .live p (reparts H q) keep f (r.1, bare t r.2)) : WentLate' X p H keep f r := by
  cases f with
  | done => exact h.elim
  | fail => exact h
  | send z k =>
    obtain ⟨a, v, b, c⟩ := h
    refine ⟨a, v, b, ?_⟩
    by_cases u : (H.sending (z.body keep) z.echo z.lists z.spread z.step).IsLast
    · obtain ⟨c1, c2, -⟩ := Eq.mp (@if_pos _ (_) u _ _ _) c
      exact Eq.mpr (@if_pos _ (_) u _ _ _) ⟨c1, c2⟩
    · obtain ⟨c1, c2⟩ := Eq.mp (@if_neg _ (_) u _ _ _) c
      exact Eq.mpr (@if_neg _ (_) u _ _ _) ⟨c1, t, q, c2, fun e => absurd e hn⟩
  | ask z k =>
    cases z with
    | store key share =>
      obtain ⟨a, b, -, v, w, c1, c2, c3, -, c5⟩ := h
      exact ⟨a, b, v, w, c1, c2, ⟨t, q, c3, fun e => absurd e hn⟩, c5 rfl⟩
    | _ => exact h.elim
theorem went_of {t c lst} {r : Reshare.Out} (hn : H.l.n ≠ 0) (h : Went X .live p (reparts H q) c lst (r.1, bare t r.2) y) : Went' X p H c lst r y := by
  cases y with
  | stored => exact h
  | late keep k => exact late_of hn h
  | early k lock =>
    dsimp only [Went, Went'] at h ⊢
    generalize k c lst = f at h ⊢
    cases f with
    | send z k' => obtain ⟨a, v, b1, b2, b3⟩ := h; exact ⟨a, v, b1, b2, t, q, b3, fun e => absurd e hn⟩
    | done κ => exact ⟨h.1, late_of (H := Reshare.passed H) hn h.2⟩
    | _ => exact h.elim
theorem round_shut (hG : Laid G) (h : InnerAt X p s H y) (ht : s.ch.tail.val ≠ []) (inc : Slice U8) (seed : Dig) :
    reshare.Reshare.step (X := X.ext) s inc ⦃ r => let c := unframe (bytes inc.val); match H.testAt X c.1 c.2 with
      | .error (a, w) => Closed r.2.ch ∧ ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
      | .ok x => Went' X p (keyAfter X H p.kem seed x c.1 (bytes s.ch.tail.val)) (H.landingAt X x c.1).r (H.landingAt X x c.1).lst r y ⦄ := by
  rw [@step_eq X.ext]
  refine spec_bind (land_shut h ht inc) fun ⟨r, s'⟩ ⟨c, e, cl, T⟩ => ?_
  obtain rfl : s' = _ := e
  obtain ⟨t, q, h, first⟩ := h
  dsimp only at T ⊢
  generalize unframe (bytes inc.val) = u at T ⊢
  cases e : H.testAt X u.1 u.2 with
  | error w =>
    obtain ⟨a, w⟩ := w
    simp only [e] at T
    obtain ⟨b, rfl, T⟩ := T
    exact (spec_ok _).2 ⟨cl, b, rfl, T⟩
  | ok x =>
  simp only [e] at T
  obtain ⟨d, rfl, D, hc⟩ := T
  have k := took_afterAt X H (host p.kem seed) x u.1
  have st : H.l.start = 0 := h.waiting.1.base.plain.1
  have rd : c.round.val = H.l.n + 2 := by have : c.round.val + H.l.start = H.l.n + 1 + 1 + 0 := hc.round; omega
  have n1 : (keyAfter X H p.kem seed x u.1 (bytes s.ch.tail.val)).l.n = H.l.n + 1 := k.n
  dsimp only
  by_cases n : H.l.n = 0
  · have kt : (keyAfter X H p.kem seed x u.1 (bytes s.ch.tail.val)).l.task = H.l.task := k.t
    have ks : (keyAfter X H p.kem seed x u.1 (bytes s.ch.tail.val)).l.party = H.l.party := k.party
    cases h with
    | greet w _ g a b =>
      unfold dispatch
      simp only [rd, n]
      refine spec_bind (Shut.transfer (deal_bare (E := X.ext) { s with ch := c } d) (deal_shut w.base n (o := host p.kem seed) ⟨(g rfl).seed, (g rfl).sent, (g rfl).secrets, (g rfl).sized⟩
        ⟨(first n).1, (first n).2.1⟩ (v := shutView X H x u.1 (bytes s.ch.tail.val)) (by simpa [n] using hc) D)) fun ⟨r, s2⟩ ⟨m, r1, r2, r3, r4, r5, r6⟩ => ?_
      dsimp only at r1 r2 r3 r4 r5 r6
      subst r1
      refine spec_mono (P₀ := fun r => Went X .live p (reparts (keyAfter X H p.kem seed x u.1 (bytes s.ch.tail.val)) q) (H.landingAt X x u.1).r
        (H.landingAt X x u.1).lst (r.1, bare t r.2) _) ?_ fun r z => went_of (by omega) z
      unfold keyAfter at kt ks n1 ⊢
      replace kt : (reparts (rehash (H.afterAt X (host p.kem seed) x u.1) (shutView X H x u.1 (bytes s.ch.tail.val))) q).l.task = (reparts H q).l.task := kt
      replace ks : (reparts (rehash (H.afterAt X (host p.kem seed) x u.1) (shutView X H x u.1 (bytes s.ch.tail.val))) q).l.party = (reparts H q).l.party := ks
      replace n1 : (reparts (rehash (H.afterAt X (host p.kem seed) x u.1) (shutView X H x u.1 (bytes s.ch.tail.val))) q).l.n = H.l.n + 1 := n1
      generalize reparts (rehash (H.afterAt X (host p.kem seed) x u.1) (shutView X H x u.1 (bytes s.ch.tail.val))) q = H1 at *
      rw [show H.l.task = H1.l.task from kt.symm, show H.l.party = H1.l.party from ks.symm] at r3
      rw [← kt, ← ks]
      have f : H1.l.fields = [.deal false, .deal true] := by rw [fields_eq r2.t r2.plain.2, n1, n]; rfl
      simp only [uncurry_apply_pair, bind_tc_ok]
      refine spec_bind (Shut.transfer (Shut.send_bare (E := X.ext) s2.ch m) (r2.send (.inl rfl) (by omega) (by simp [f, isTagged])
        (fun _ => sized_of_values fun g hg => by rcases List.mem_pair.1 (f ▸ hg : g ∈ [_, _]) with rfl | rfl <;> simp) (back_of_quiet X rfl) r3))
        fun ⟨v, c'⟩ ⟨v1, v2⟩ => (spec_ok _).2 ⟨not_last r2 (.inl rfl) (by simp [f]), v, rfl, v1, ?_⟩
      exact .deal v2 (n1.trans (by rw [n])) r4 (fun z => r5 ▸ a (by rw [← kt, ← ks]; exact z)) (r6 ▸ b)
    | deal w z | lock w z | sum w z | coin w z | rows w z | stored w z => exact absurd (n.symm.trans z) (by decide)
  · obtain ⟨e1, e2⟩ := after_parts (X := X) (q := q) n (host p.kem seed) x u.1
    obtain ⟨a1, a2, -, _, a3⟩ := afterAt_eq (X := X) x u.1 n (host p.kem seed)
    have hc' : ChannelIs .live (decide ((reparts H q).l.n = 1)) 0 (bareCh c)
        (rehash ((reparts H q).afterAt X (host p.kem seed) x u.1) (shutView X H x u.1 (bytes s.ch.tail.val))) := by
      rw [e1]
      exact hc.congr k.t k.party k.n (show (H.afterAt X (host p.kem seed) x u.1).l.sid = _ by rw [k.link]; rfl) rfl
        (show (H.afterAt X (host p.kem seed) x u.1).l.start = _ by rw [k.link]; rfl) a1 fun _ => a2
    have z := went_shut hG h n (host p.kem seed) hc' cl (landed_parts D q)
    rw [e1, e2] at z
    exact spec_mono (Shut.transfer (dispatch_bare (E := X.ext) { s with ch := c } t d (by show c.round.val ≠ 2; omega)) z) fun r w => went_of (by omega) w
theorem confirm_shut (h : InnerAt X p s H y) (ht : s.ch.tail.val ≠ []) (inc : Slice U8) : let c := unframe (bytes inc.val)
    reshare.Reshare.confirm (X := X.ext) s inc ⦃ r => r = .Ok () ↔ (y matches .stored _) ∧ ∃ x, H.testAt X c.1 c.2 = .ok x ⦄ := by
  have L := land_shut h ht inc
  have S := shown h
  have rd : s.ch.round.val = H.l.n + 1 := by have : s.ch.round.val + H.l.start = H.l.n + 1 + 0 := S.ch.round; have := S.plain.1; omega
  have cn := S.count
  unfold reshare.Reshare.confirm
  rw [require_eq]
  by_cases r7 : s.ch.round = 7#usize
  swap
  · rw [if_neg (by simpa using r7)]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq, spec_ok]
    refine ⟨nofun, fun u => absurd (UScalar.eq_of_val_eq ?_) r7⟩
    cases y with
    | stored => rw [rd, show H.l.n = 6 from cn]; rfl
    | _ => cases u.1
  have n6 : H.l.n = 6 := by rw [r7] at rd; simpa using rd.symm
  obtain ⟨keep, rfl⟩ : ∃ keep, y = .stored keep := by
    cases y with
    | stored keep => exact ⟨keep, rfl⟩
    | early => have := cn.1; omega
    | late => have := cn.2; omega
  rw [if_pos (decide_eq_true r7)]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  unfold reshare.Reshare.land at L
  rw [if_neg (by rw [r7]; decide)] at L
  obtain ⟨z, ez, c, -, -, T⟩ := spec_imp_exists L
  obtain ⟨⟨r, c'⟩, et, e'⟩ := MoulinSealed.of_bind ez
  obtain rfl := Result.ok_injective e'
  rw [et, bind_tc_ok]
  dsimp only at T
  split at T
  · rename_i a w ex
    obtain ⟨b, rfl, -⟩ := T
    simp only [uncurry_apply_pair, bind_tc_ok, residual_eq, spec_ok, ex]
    exact ⟨nofun, fun u => nomatch u.2⟩
  · rename_i x ex
    obtain ⟨d, rfl, -⟩ := T
    simp only [uncurry_apply_pair, bind_tc_ok, spec_ok]
    exact ⟨fun _ => ⟨trivial, x, ex⟩, fun _ => trivial⟩
end Refine.Moulin.ShutMove
