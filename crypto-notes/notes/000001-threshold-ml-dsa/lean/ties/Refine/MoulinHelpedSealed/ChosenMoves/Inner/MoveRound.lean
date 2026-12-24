import Refine.MoulinHelpedSealed.ChosenMoves.Inner.MoveWent
import Refine.MoulinHelpedSealed.Keys.Inner.Greet
import Refine.MoulinHelpedSealed.Inner.Land
import Refine.MoulinHelpedSealed.Inner.First
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # The inner resharing meets its claim -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Helped.ShutMove
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Reshare
open moulin_helped.reshare (Reshare)
open Refine.Helped.Shut (bareCh viewCh rehash shutView)
open Refine.Helped.ShutKey (host keyAfter greeting)
variable {G : Setup} {X : Tables} {p : Fixed G} {s : Reshare} {H K : Here G} {y : Pos G} {q : List Bytes} {early : Bool} {ch : channel.Channel} {t : committee.Task}

/-! ## Other parts of the task -/
theorem field_parts {l : Link G} {c f} (h : FieldIs l c f) (q) : FieldIs { l with parts := q } c f := ⟨h.route, h.called, h.senders, h.entry, h.targets, h.given⟩
theorem round_parts {l : Link G} (h : RoundOk l) (q) : RoundOk { l with parts := q } := { h with }
theorem flies_parts (h : Flies .live H) (q) : Flies .live (reparts H q) := ⟨round_parts h.ok q, h.keyed, h.echoes, h.spread⟩
theorem message_parts {b m} (h : MessageIs X .live H b m) (q) : MessageIs X .live (reparts H q) b m := ⟨h.fields.imp fun _ _ f => field_parts f q, h.entries⟩
theorem channel_parts (h : ChannelIs .live early 0 ch H) (q) : ChannelIs .live early 0 ch (reparts H q) := h.congr rfl rfl rfl rfl rfl rfl rfl fun _ => rfl
theorem after_parts (hn : H.l.n ≠ 0) (o x common) : (reparts H q).afterAt X o x common = reparts (H.afterAt X o x common) q ∧
    (reparts H q).landingAt X x common = H.landingAt X x common := by
  obtain ⟨⟨_⟩⟩ := H
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ⟨rfl, rfl⟩
theorem Holding.waits (h : Holding X p s H y) : s.ch.fields.val ≠ [] ∧ (H.l.n ≠ 3 → Flies .live H) ∧ (H.l.n = 1 ∨ H.l.n = 2 → H.Named X) ∧ (H.l.n = 3 → H.lists = false ∧ H.echo = ∅) ∧
    match y with | .early _ lk => H.l.n ≤ 2 ∧ lk = decide (H.l.n = 2) | .late .. => 3 ≤ H.l.n ∧ H.l.n ≤ 7 | .stored _ => H.l.n = 8 := by
  have ne {e} (W : Waiting' X .live p e s H) : s.ch.fields.val ≠ [] := fun u => W.waits.2 (by
    have := W.waits.1.fields.length_eq
    rw [show s.ch.fields.val = [] from u] at this
    exact List.length_eq_zero_iff.1 this.symm)
  cases h with
  | greet w n => exact ⟨ne w, fun _ => w.flies, by omega, by omega, by omega, by simp [n]⟩
  | deal w n N => exact ⟨ne w, fun _ => w.flies, fun _ => N, by omega, by omega, by simp [n]⟩
  | lock w n N => exact ⟨ne w, fun _ => w.flies, fun _ => N, by omega, by omega, by simp [n]⟩
  | sum b n i q f => exact ⟨fun u => (by have := f.length_eq; rw [u] at this; cases this), fun u => absurd n u, by omega, fun _ => ⟨q.1, q.2.2⟩, by omega, by omega⟩
  | test w n hk => exact ⟨ne w, fun _ => w.flies, by omega, by omega, by omega, by omega⟩
  | stored w n => exact ⟨ne w, fun _ => w.flies, by omega, by omega, n⟩
theorem shown (h : InnerAt X p s H y) : Shown X p s H y := by
  obtain ⟨-, t, q, K, cd, h, -, kd⟩ := h
  obtain ⟨W, -, sp, bk, nw⟩ := h.base
  obtain ⟨w1, w2, w3, w4, w5⟩ := h.waits
  have c := channel_parts W.ch K.l.parts
  obtain rfl | ⟨n5, rfl⟩ := cd
  · exact ⟨W.t, ⟨_, .inl rfl, c⟩, W.sound, W.ch.member, fun n => flies_parts (w2 n) K.l.parts, bk, ⟨W.plain.1, W.plain.2, W.long⟩, sp, w1, kd, w3, fun n => nw n, w4, by cases y <;> exact w5⟩
  · exact ⟨W.t, ⟨_, .inr ⟨n5, rfl⟩, c⟩, W.sound, W.ch.member, fun n => let f := flies_parts (w2 n) H.l.parts; ⟨f.ok, fun _ _ => ⟨by omega, kd (by omega)⟩, f.echoes, f.spread⟩, bk,
      ⟨W.plain.1, W.plain.2, W.long⟩, sp, w1, kd, fun n => by omega, fun n => nw n, w4, by cases y <;> exact w5⟩
theorem listed (h : InnerAt X p s H y) (tail) : InnerAt X p { s with ch := { s.ch with tail := tail } } H y := h
theorem safe_of (h : Safe (bare t s)) : ∃ z, Reshare.forget s = .ok z := by
  obtain ⟨z, e⟩ := h
  rw [show Reshare.forget (bare t s) = _ from forget_put s t _] at e
  exact (Shut.of_bind e).imp fun _ u => u.1
theorem test_coded (cd : Coded H K) (h : Holding X p s (reparts K q) y) (c pv) : (reparts K q).testAt X c pv = H.testAt X c pv := by
  obtain rfl | ⟨n5, rfl⟩ := cd
  · rfl
  · obtain ⟨W, -, -, -, nw⟩ := h.base
    obtain ⟨a, b⟩ := nw (show 2 < H.l.n by omega)
    exact test_forgot (H := H) (disjoint_old_new W.sound.task) a b c pv

/-! ## The tests of a reply -/
theorem take_closes [E : moulin_majority.Ext] {inc a c} (e : channel.Channel.take ch inc = ok (.Err a, c)) : c = { ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ } := by
  unfold channel.Channel.take at e
  obtain ⟨⟨r, c'⟩, e', e⟩ := Shut.of_bind e
  obtain rfl := Shut.test_closes ch e'
  cases r with
  | Err b =>
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, residual_eq, bind_tc_ok] at e
    cases Result.ok_injective e; rfl
  | Ok d =>
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at e
    obtain ⟨_, -, e⟩ := Shut.of_bind e
    obtain ⟨_, -, e⟩ := Shut.of_bind e
    obtain ⟨_, -, e⟩ := Shut.of_bind e
    cases Result.ok_injective e
theorem take_bare (h : Holding X p s H y) (n0 : H.l.n ≠ 0) (inc : Slice U8) : channel.Channel.take (X := X.ext) s.ch inc ⦃ r => let u := unframe (bytes inc.val)
    Reshare.Lands X .live H u (fun x d => Reshare.Got .live H d x u.1 ∧ ChannelIs .live (decide (H.l.n = 1)) 0 r.2 { H with l := H.linkAt X x u.1 }) r.1 ⦄ := by
  cases h with
  | greet w n => exact absurd n n0
  | deal w n =>
    rw [decide_eq_true n]
    exact spec_mono (w.base.ch.take_spec w.flies w.waits n0 inc) fun r hr => lands_of nofun hr.1 rfl rfl (by omega)
  | lock w n | test w n | stored w n =>
    rw [decide_eq_false (by omega)]
    exact spec_mono (w.base.ch.take_spec w.flies w.waits n0 inc) fun r hr => lands_of nofun hr.1 rfl rfl (by omega)
  | sum b n i q f =>
    rw [decide_eq_false (by omega)]
    have e : H.l.fields = [.sum (partyList H.l.task) (formA ++ formB)] := by rw [fields_eq (l := H.l) b.t b.plain.2, n]; rfl
    refine spec_mono (b.ch.take_split e slimA slimB f n0 (by omega) inc) fun r ⟨a, _⟩ => ?_
    unfold Reshare.Lands Reshare.Got
    simp only [if_pos n, if_true]
    cases hx : H.l.cut (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 with
    | none => rw [hx] at a; simp only [Here.testAt, hx]; exact ⟨_, a.1, fun _ => rfl⟩
    | some x => rw [hx] at a; rw [testAt_one e hx]; exact a.imp fun d u => ⟨u.1, ⟨u.2.1, _, hx⟩, u.2.2⟩
/-- A reply past the first, with a list. -/
theorem take_shut (h : Holding X p (bare t s) H y) (n0 : H.l.n ≠ 0) (ht : s.ch.tail.val ≠ []) (inc : Slice U8) :
    channel.Channel.take (X := X.ext) s.ch inc ⦃ r => let u := unframe (bytes inc.val); match H.testAt X u.1 u.2 with
      | .error (a, w) => Safe (bare t { s with ch := r.2 }) ∧ ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
      | .ok x => ∃ d, r.1 = .Ok d ∧ Reshare.Got .live H d x u.1 ∧ bytes r.2.view.val = shutView X H x u.1 (bytes s.ch.tail.val) ∧
          ∃ a, ChannelIs .live (decide (H.l.n = 1)) 0 (viewCh r.2 a) { H with l := H.linkAt X x u.1 } ⦄ := by
  obtain ⟨⟨r, c₀⟩, e0, T⟩ := spec_imp_exists (take_bare h n0 inc)
  have g := ShutKey.take_two (X := X) (ch := s.ch) e0
  have W := h.base.1
  replace T := (if_pos rfl).mp T
  dsimp only at T ⊢
  split at T
  · rename_i x ex
    obtain ⟨d, rfl, hd, c⟩ := T
    obtain ⟨w, ew, g⟩ := g
    have hw : d.common.all ⦃ r => bytes r.val = (unframe (bytes inc.val)).1 ⦄ := by
      unfold Reshare.Got at hd; split at hd; exacts [hd.1.shared.all_spec, hd.shared.all_spec]
    rw [ew, spec_ok] at hw
    rw [g]
    simp only [ex]
    refine spec_bind (Shut.chained_shut (X := X) s.ch.view w (t := s.ch.tail.deref) (by rwa [deref_val])) fun v ev => (spec_ok _).2 ⟨d, rfl, hd, ?_, c₀.view, ?_⟩
    · show bytes v.val = _
      rw [ev, hw, deref_val, shutView, if_neg n0, ← W.ch.view n0]; rfl
    · have : viewCh (ShutKey.putCh c₀ v s.ch.tail) c₀.view = c₀ := by
        have u := c.tail
        obtain ⟨_⟩ := c₀
        simp only [viewCh, bareCh, ShutKey.putCh, channel.Channel.mk.injEq, true_and, and_true]
        exact (alloc.vec.Vec.ext _ _ u).symm
      rw [this]; exact c
  · rename_i a w ex
    obtain ⟨b, rfl, T⟩ := T
    obtain rfl := take_closes (E := X.ext) e0
    rw [show channel.Channel.take (X := X.ext) s.ch inc = _ from g]
    simp only [ex]
    exact (spec_ok _).2 ⟨safe (W.congr (W.ch.fields _ _) rfl rfl rfl), b, rfl, T⟩
/-- The first reply. -/
theorem open_shut (w : Waiting' X .live p false (bare t s) (reparts H q)) (n : H.l.n = 0) (first : owned s.task.parts.val = H.l.parts ∧ H.l.parts.length ≤ 9)
    (ht : s.ch.tail.val ≠ []) (inc : Slice U8) :
    channel.Channel.open (X := X.ext) s.ch s.task inc ⦃ r => let u := unframe (bytes inc.val); match H.testAt X u.1 u.2 with
      | .error (a, w) => Safe (bare t { s with ch := r.2 }) ∧ ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
      | .ok x => ∃ d, r.1 = .Ok d ∧ LandedIs .live H.l d x u.1 ∧
          ChannelIs .live false 0 (bareCh r.2) (rehash { H with l := H.linkAt X x u.1 } (shutView X H x u.1 (bytes s.ch.tail.val))) ⦄ := by
  have wt : Waits X .live (bareCh s.ch) H := ⟨message_parts w.waits.1 H.l.parts, w.waits.2⟩
  have hc : ChannelIs .live false 0 (bareCh s.ch) H := channel_parts w.base.ch H.l.parts
  obtain ⟨⟨r, c⟩, et, T, rfl⟩ := spec_imp_exists (Shut.test_shut hc (flies_parts w.flies H.l.parts) wt inc)
  dsimp only [Takes] at T ⊢
  generalize unframe (bytes inc.val) = u at T ⊢
  unfold channel.Channel.open
  cases e : H.testAt X u.1 u.2 with
  | error z =>
    obtain ⟨a, z⟩ := z
    simp only [e] at T
    obtain ⟨b, rfl, T⟩ := T
    simp only [et, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, residual_eq]
    exact (spec_ok _).2 ⟨safe (w.base.congr (w.base.ch.fields _ _) rfl rfl rfl), b, rfl, T⟩
  | ok x =>
    simp only [e] at T
    obtain ⟨d, rfl, D, -⟩ := T
    have f0 : H.l.fields[(0#usize).val]? = some .nonces := by
      rw [← (first_flies .live hc.group.sound n w.base.plain.2).2, List.head?_eq_getElem?]; rfl
    have m := List.mem_of_getElem? f0
    obtain ⟨pv, cx, -⟩ := D.cut
    simp only [et, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_assoc_eq]
    refine spec_bind (D.at_spec (List.getElem?_eq_some_iff.1 f0).1) fun z hz =>
      spec_bind (Shut.session_nine (X := X) first.1 (first.2.trans (by omega)) z (hz.trans (listed_slice D.ok cx f0 rfl)) fun b hb => ?_) fun a ha =>
      spec_bind D.all_spec fun s1 hs1 => spec_bind (Shut.chained_shut (X := X) a s1 (by rwa [deref_val])) fun v hv => ?_
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
      exact bytes_size D.ok cx m rfl hj
    have ea : bytes a.val = H.ridAt X x := by rw [ha, Here.ridAt, if_pos n]; rfl
    exact (spec_ok _).2 ⟨d, rfl, D, hc.group, hc.member, hc.me, fun _ => ea, fun _ => by
      show bytes v.val = shutView ..
      rw [hv, ea, hs1, deref_val, shutView, if_pos n], by show 2 + H.l.start = H.l.n + 1 + 1 + 0; have : H.l.start = 0 := w.base.plain.1; omega,
      hc.small, hc.keys, hc.own, hc.runs, hc.erased, rfl⟩

/-! ## The round -/
theorem late_of {keep f} {r : Reshare.Out} (hn : H.l.n ≠ 0) (cd : Coded H K) (kd : H.Keyed) (sl : r.2.task.sealed = true) (five : H.l.n = 5 → K = H)
    (h : Late X p (reparts K q) keep f (r.1, bare t r.2)) : WentLate' X p H keep f r := by
  have sent {s' b e l st y} (g : Holding X p s' ((reparts K q).sending b e l false st) y) (z) :
      ((reparts K q).sending b e l false st).messageAt X z = (H.sending b e l false st).messageAt X z := by
    obtain rfl | ⟨n5, rfl⟩ := cd
    · rfl
    · obtain ⟨W, -, -, -, nw⟩ := g.base
      exact sent_forgot (role := .live) (H := H.sending b e l false st) (disjoint_old_new W.sound.task) (nw (show 2 < H.l.n by omega)).1 (fun f hf => among_new W (show 3 ≤ H.l.n by omega) f hf) z
  have cs (b e l sp st) : Coded (H.sending b e l sp st) (K.sending b e l sp st) := by
    obtain rfl | ⟨n5, rfl⟩ := cd
    exacts [.inl rfl, .inr ⟨n5, rfl⟩]
  have el : K.l = H.l := by obtain rfl | ⟨-, rfl⟩ := cd <;> rfl
  cases f with
  | done => exact h.elim
  | fail => exact ⟨h.1.trans (by obtain rfl | ⟨-, rfl⟩ := cd <;> rfl), safe_of h.2⟩
  | send z k =>
    obtain ⟨a, v, b, c⟩ := h
    by_cases u : (H.sending (z.body keep) z.echo z.lists z.spread z.step).IsLast
    · have u' : ((reparts K q).sending (z.body keep) z.echo z.lists z.spread z.step).IsLast := by obtain rfl | ⟨-, rfl⟩ := cd <;> exact u
      obtain ⟨c1, c2, c3, c4⟩ := Eq.mp (@if_pos _ (_) u' _ _ _) c
      obtain rfl | ⟨n5, rfl⟩ := cd
      · exact ⟨a, v, b, Eq.mpr (@if_pos _ (_) u _ _ _) ⟨c1, c2, c3, c4.congr rfl rfl rfl rfl rfl rfl rfl fun _ => rfl⟩⟩
      · exact absurd (show H.l.n = 3 from c2) (by omega)
    · have u' : ¬ ((reparts K q).sending (z.body keep) z.echo z.lists z.spread z.step).IsLast := by obtain rfl | ⟨-, rfl⟩ := cd <;> exact u
      obtain ⟨c1, c2⟩ := Eq.mp (@if_neg _ (_) u' _ _ _) c
      have sp : z.spread = false := c2.base.2.2.1
      refine ⟨a, v, b.trans ?_, Eq.mpr (@if_neg _ (_) u _ _ _) ⟨c1, ⟨sl, t, q, _, cs .., c2, fun e => absurd e hn, fun _ => kd⟩, fun n5 => ?_⟩⟩
      · rw [sp] at c2 ⊢; exact sent c2 _
      · obtain rfl := five n5
        have : ChannelIs .live (decide (K.l.n = 1)) 0 _ _ := c2.base.1.ch
        rw [decide_eq_false (show ¬ K.l.n = 1 by omega)] at this
        exact this.congr rfl rfl rfl rfl rfl rfl rfl fun _ => rfl
  | ask z k =>
    cases z with
    | store key share =>
      obtain ⟨a, b, v, w, c1, c2, c3, c5⟩ := h
      have et : (reparts K q).l.task = H.l.task := congrArg (·.task) el
      have ep : (reparts K q).l.party = H.l.party := congrArg (·.party) el
      rw [et] at b c2 c3
      rw [ep] at c5
      refine ⟨a, b, v, w, c1, c2.trans (sent c3 _), ⟨sl, t, q, _, cs .., c3, fun e => absurd e hn, fun _ => kd⟩, ?_⟩
      obtain rfl | ⟨n5, rfl⟩ := cd
      · exact c5
      · obtain ⟨W, -, -, -, nw⟩ := c3.base
        replace W : Reshare.Base X .live p (decide (H.l.n = 1)) _ _ := W
        rw [decide_eq_false (show ¬ H.l.n = 1 by omega)] at W
        have := storedAt_forgot (H := (reparts H q).sending {} H.l.task.receivers false false .other) W (nw (show 2 < H.l.n by omega)).1 (share keep)
        exact (show storedAt p (reparts (forgot H) q) (share keep) = storedAt p H (share keep) from this) ▸ c5
    | _ => exact h.elim
theorem went_of {c lst} {r : Reshare.Out} (hn : H.l.n ≠ 0) (cd : Coded H K) (kd : H.Keyed) (sl : r.2.task.sealed = true) (e : (y matches .early ..) ∨ H.l.n = 5 → K = H)
    (h : Moved X p (reparts K q) c lst (r.1, bare t r.2) y) : Went' X p H c lst r y := by
  cases y with
  | stored => exact ⟨h.1, safe_of h.2⟩
  | late keep k =>  exact late_of hn cd kd sl (fun u => e (.inr u)) h
  | early k lock =>
    obtain rfl := e (.inl rfl)
    dsimp only [Moved, Went'] at h ⊢
    generalize k c lst = f at h ⊢
    cases f with
    | send z k' => obtain ⟨a, v, b1, b2, b3⟩ := h; exact ⟨a, v, b1, b2, sl, t, q, _, .inl rfl, b3, fun e => absurd e hn, fun _ => kd⟩
    | done κ => exact ⟨h.1, late_of (H := Reshare.passed K) (K := Reshare.passed K) hn (.inl rfl) kd sl (fun _ => rfl) h.2⟩
    | _ => exact h.elim
/-- Round 2, on the sealed task. -/
theorem deal_shut (w : Waiting' X .live p false (bare t s) (reparts H q)) (h0 : H.l.n = 0) {o : Host} (hg : GreetingIs s.greeting o.seed H) (sa : Shares p s H)
    (sl : s.task.sealed = true) (ht : s.task.group = t.group ∧ owned s.task.parts.val = H.l.parts) {x : Cut G} {common v : Bytes} {c : channel.Channel}
    (hc : ChannelIs .live false 0 (bareCh c) (rehash { H with l := H.linkAt X x common } v)) {d : wire.Landed} (hd : LandedIs .live H.l d x common) :
    @dispatch X.ext { s with ch := c } d ⦃ r => Went' X p (rehash (H.afterAt X o x common) v) (H.landingAt X x common).r (H.landingAt X x common).lst r
      (.early (afterGreet H.l.task H.l.party) false) ⦄ := by
  let _ := X.ext
  have h := w.base
  have k := took_afterAt X H o x common
  obtain ⟨pv, hx, -⟩ := hd.cut
  have rd : c.round.val = 2 := by
    have : c.round.val + H.l.start = H.l.n + 1 + 1 + 0 := hc.round
    have : H.l.start = 0 := h.plain.1
    omega
  unfold dispatch
  refine spec_bind hc.group.olds_spec fun ov eo => spec_bind (hc.among (ls := H.l.task.partyList) (fun _ u => List.mem_append_left _ u) (ps := ov.deref)
    (by rw [deref_val]; exact eo)) fun old _ => ?_
  simp only [rd, core.mem.take, pairs.Greeting.Insts.CoreDefaultDefault.default, secret_new, empty_eq, bind_tc_ok, uncurry_apply_pair]
  have fin := fun g (hg : GreetingIs g o.seed H) => finish_shut X (H := H) (context_nine X (ht.1 ▸ h.task.group) h.new_ne ht.2) h.attempts h0 h.plain.2 hg
    (fun j hj ne u e => by have := h.keys rfl j hj ne (.inr u); rw [show (reparts H q).keys j = [] from e] at this; cases this) hc hd
  refine spec_bind (fin _ hg) fun ⟨r, c1⟩ ⟨r1, r2⟩ => ?_
  dsimp only at r1 r2
  subst r1
  have e : (H.afterAt X o x common).l.start = H.l.start ∧ (H.afterAt X o x common).l.attempts = H.l.attempts ∧ (H.afterAt X o x common).l.fast = H.l.fast := by rw [k.link]; exact ⟨rfl, rfl, rfl⟩
  have kf (j) := keys_first X (H := H) h.sound h.ch.member h0 h.plain.2 hx o j
  have nm : (reparts (rehash (H.afterAt X o x common) v) q).Named X := named_first (X := X) (H := H) (x := x) (common := common) h.sound h0 o
  replace r2 : ChannelIs .live true 0 (bareCh c1) (reparts (rehash (H.afterAt X o x common) v) q) := r2.congr rfl rfl rfl rfl rfl rfl rfl fun _ => rfl
  have kt : (rehash (H.afterAt X o x common) v).l.task = H.l.task := k.t
  have ks : (rehash (H.afterAt X o x common) v).l.party = H.l.party := k.party
  have kn : (rehash (H.afterAt X o x common) v).l.n = H.l.n + 1 := k.n
  have pl : (rehash (H.afterAt X o x common) v).l.start = 0 ∧ (rehash (H.afterAt X o x common) v).l.attempts = 0 ∧ (rehash (H.afterAt X o x common) v).l.fast = false :=
    ⟨e.1.trans h.plain.1, e.2.1.trans h.plain.2, e.2.2.trans h.long⟩
  rw [show (H.afterAt X o x common).keys = (rehash (H.afterAt X o x common) v).keys from rfl] at kf
  clear k e fin
  generalize rehash (H.afterAt X o x common) v = H1 at *
  have B (g own) : Reshare.Base X .live p true (bare t { s with ch := c1, greeting := g, own := own }) (reparts H1 q) := by
    refine ⟨kt.trans h.t, r2, by show TaskIs t H1.l.task q; rw [kt]; exact h.task, ⟨pl.1, pl.2.1⟩, h.next, .inl rfl, fun a j hj ne _ => ?_, fun a b => ?_, pl.2.2⟩
    · replace hj : j ∈ partyList H.l.task := kt ▸ hj
      replace ne : j ≠ H.l.party := ks ▸ ne
      have := kf j
      split_ifs at this with u
      exacts [this, (congrArg List.length this).trans (h.keys a j hj ne (.inr u))]
    · replace b : H.l.party ∈ H.l.task.receivers := by rw [← kt, ← ks]; exact b
      have := kf H.l.party
      rw [if_neg (by
        have n : H.l.party ∉ H.l.task.parties := fun u => h.apart u b
        have nd : (partyList H.l.task).Nodup := h.sound.nodup
        rw [show H.l.task = p.t from h.t] at n nd ⊢
        simp only [greeted, if_neg n]; exact nd.not_mem_erase)] at this
      show H1.keys H1.l.party = []
      rw [ks, this]; exact h.own a b
  have n1 : (reparts H1 q).l.n = 1 := by show H1.l.n = 1; omega
  have b := B s.greeting s.own
  have f : (reparts H1 q).l.fields = [.deal true] := by rw [fields_eq b.t b.plain.2, n1]; rfl
  simp only [uncurry_apply_pair]
  refine deal_ok b n1 (fun _ => nm) fun ow m o1 hm => ?_
  rw [finish_sealed _ (by exact sl)]
  refine spec_mono (finish_send' (Shut.transfer (Shut.send_bare (E := X.ext) c1 m) ((B s.greeting ow).send plain_other (by omega) (by simp [f, isTagged])
    (fun _ => sized_of_values fun g hg => by rw [fields_sending plain_other, f, List.mem_singleton] at hg; subst hg; simp) (fun _ => back_of_quiet X rfl) hm))
    fun r u => by have := u.2.base.round; simp only [Here.sending, Here.staged, bareCh] at this; omega) ?_
  rintro _ ⟨v, c', rfl, v1, v2⟩
  rw [← kt, ← ks]
  refine ⟨not_last (b := (dealing H1.l.task H1.l.party).body H1.own) (e := (dealing H1.l.task H1.l.party).echo) (l := false) b plain_other (.inr (by simp [f])) (by simp [f]), v, rfl, v1, sl, t, q, _, .inl rfl, ?_, fun u => absurd (n1.symm.trans u) (by decide), fun _ => b.keyed rfl (by omega)⟩
  exact .deal ⟨v2.base.congr v2.base.ch rfl rfl rfl, v2.flies, v2.waits, v2.back, v2.spread⟩ n1 (nm.congr rfl rfl rfl rfl rfl rfl) o1 fun u => sa (by rw [← kt, ← ks]; exact u)
theorem round_shut (hG : Laid G) (h : InnerAt X p s H y) (ht : s.ch.tail.val ≠ []) (inc : Slice U8) (seed : Dig) :
    Reshare.round (X := X.ext) s inc ⦃ r => let c := unframe (bytes inc.val); match H.testAt X c.1 c.2 with
      | .error (a, w) => (∃ z, Reshare.forget r.2 = .ok z) ∧ ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
      | .ok x => Went' X p (keyAfter X H p.kem seed x c.1 (bytes s.ch.tail.val)) (H.landingAt X x c.1).r (H.landingAt X x c.1).lst r y ⦄ := by
  have S := shown h
  obtain ⟨sl, t, q, K, cd, h, first, kd⟩ := h
  have el : K.l = H.l := by obtain rfl | ⟨-, rfl⟩ := cd <;> rfl
  have rd : s.ch.round.val = H.l.n + 1 := h.base.1.round.trans (by rw [← el]; rfl)
  rw [@round_eq X.ext]
  unfold land
  by_cases n : H.l.n = 0
  · obtain rfl : K = H := cd.resolve_right fun u => by omega
    rw [if_pos (UScalar.eq_of_val_eq (by rw [rd, n]; rfl))]
    cases h with
    | greet w _ g a =>
      refine spec_bind (open_shut w n (first n).2 ht inc) fun ⟨r, c⟩ T => ?_
      dsimp only at T ⊢
      generalize unframe (bytes inc.val) = u at T ⊢
      cases e : K.testAt X u.1 u.2 with
      | error z =>
        simp only [e] at T
        obtain ⟨sf, b, rfl, T⟩ := T
        exact (spec_ok _).2 ⟨safe_of sf, b, rfl, T⟩
      | ok x =>
        simp only [e] at T
        obtain ⟨d, rfl, D, hc⟩ := T
        exact deal_shut w n (o := host p.kem seed) ⟨g.seed, g.sent, g.secrets, g.sized⟩ a sl ⟨(first n).1, (first n).2.1⟩ hc D
    | deal w z | lock w z | sum w z | test w z | stored w z => exact absurd (n.symm.trans z) (by omega)
  have n' : (reparts K q).l.n ≠ 0 := by rw [← el] at n; exact n
  rw [if_neg fun e => n (by rw [e] at rd; simpa using rd.symm)]
  refine spec_bind (take_shut h n' ht inc) fun ⟨r, c⟩ T => ?_
  dsimp only at T ⊢
  rw [test_coded cd h] at T
  generalize unframe (bytes inc.val) = u at T ⊢
  cases e : H.testAt X u.1 u.2 with
  | error z =>
    simp only [e] at T
    obtain ⟨sf, b, rfl, T⟩ := T
    exact (spec_ok _).2 ⟨safe_of sf, b, rfl, T⟩
  | ok x =>
  simp only [e] at T
  obtain ⟨d, rfl, D, vw, a, c0⟩ := T
  have k := took_afterAt X H (host p.kem seed) x u.1
  replace c0 := c0.afterAt n' (host p.kem seed)
  have z := went_shut hG h n' (host p.kem seed) (c := bareCh c) (a := a) (Shut.ChannelIs.rehash c0 vw) c0 D
  have r2 : c.round.val ≠ 2 := by
    have : c.round.val + _ = _ := c0.round
    rw [(took_afterAt X _ _ x u.1).n, (took_afterAt X _ _ x u.1).link] at this
    have st : (reparts K q).l.start = 0 := h.base.1.plain.1
    simp only [Here.linkAt] at this
    omega
  obtain ⟨e1, e2⟩ := after_parts (X := X) (H := K) (q := q) n' (host p.kem seed) x u.1
  have sv : shutView X (reparts K q) x u.1 (bytes s.ch.tail.val) = shutView X H x u.1 (bytes s.ch.tail.val) := by
    rw [shutView, shutView, if_neg n', if_neg n, ← el]; rfl
  have la : K.landingAt X x u.1 = H.landingAt X x u.1 := by obtain rfl | ⟨-, rfl⟩ := cd <;> rfl
  rw [e1, e2, sv, la] at z
  dsimp only
  rw [dispatch_sealed (E := X.ext) { s with ch := c } sl d r2]
  obtain ⟨w, ew, z⟩ := spec_imp_exists (Shut.transfer (dispatch_put (E := X.ext) { s with ch := c } t (alloc.vec.Vec.new U8) d) z)
  have tk := kept_task (E := X.ext) s.task c.tail ew (dispatch_put (E := X.ext) { s with ch := c } s.task c.tail d)
  rw [ew, spec_ok]
  have kn : (keyAfter X H p.kem seed x u.1 (bytes s.ch.tail.val)).l.n = H.l.n + 1 := k.n
  refine went_of (K := rehash (K.afterAt X (host p.kem seed) x u.1) (shutView X H x u.1 (bytes s.ch.tail.val))) (by omega) ?_ ?_ (tk ▸ sl) (fun v => ?_) z
  · obtain rfl | ⟨n5, rfl⟩ := cd
    · exact .inl rfl
    · exact .inr ⟨by omega, by rw [after_forgot n]; rfl⟩
  · intro j hj ne
    have : (keyAfter X H p.kem seed x u.1 (bytes s.ch.tail.val)).keys = H.keys := (k.kept n).2.1
    rw [this]; exact kd n j (k.t ▸ hj) (k.party ▸ ne)
  · obtain rfl : K = H := cd.resolve_right fun u => by
      have := S.count
      rcases v with v | v
      · cases y <;> first | omega | cases v
      · omega
    rfl
theorem confirm_shut (h : InnerAt X p s H y) (ht : s.ch.tail.val ≠ []) (inc : Slice U8) : let c := unframe (bytes inc.val)
    Reshare.confirm (X := X.ext) s inc ⦃ r => r = .Ok () ↔ (y matches .stored _) ∧ ∃ x, H.testAt X c.1 c.2 = .ok x ⦄ := by
  have cn := (shown h).count
  obtain ⟨sl, t, q, K, cd, h, first, kd⟩ := h
  have el : K.l = H.l := by obtain rfl | ⟨-, rfl⟩ := cd <;> rfl
  have rd : s.ch.round.val = H.l.n + 1 := h.base.1.round.trans (by rw [← el]; rfl)
  unfold Reshare.confirm
  rw [require_eq]
  by_cases r9 : s.ch.round = 9#usize
  swap
  · rw [if_neg (by simpa using r9)]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq, spec_ok]
    refine ⟨nofun, fun u => absurd (UScalar.eq_of_val_eq ?_) r9⟩
    cases y with
    | stored => rw [rd, show H.l.n = 8 from cn]; rfl
    | _ => cases u.1
  have n8 : H.l.n = 8 := by rw [r9] at rd; simpa using rd.symm
  obtain ⟨keep, rfl⟩ : ∃ keep, y = .stored keep := by
    cases y with
    | stored keep => exact ⟨keep, rfl⟩
    | early => have := cn.1; omega
    | late => have := cn.2; omega
  rw [if_pos (decide_eq_true r9)]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (take_shut h (by show K.l.n ≠ 0; rw [el]; omega) ht inc) fun ⟨r, c⟩ T => ?_
  dsimp only at T
  rw [test_coded cd h] at T
  split at T
  · rename_i a w ex
    obtain ⟨-, b, rfl, -⟩ := T
    simp only [uncurry_apply_pair, bind_tc_ok, residual_eq, spec_ok, ex]
    exact ⟨nofun, fun u => nomatch u.2⟩
  · rename_i x ex
    obtain ⟨d, rfl, -⟩ := T
    simp only [uncurry_apply_pair, bind_tc_ok, spec_ok]
    exact ⟨fun _ => ⟨trivial, x, ex⟩, fun _ => trivial⟩
theorem Waiting'.forgot {e} (w : Waiting' X .live p e s H) (ec : H.echo ⊆ H.l.task.receivers) (i : H.l.party ∈ H.l.task.receivers) (n : 3 < H.l.n) {k}
    (b : Reshare.Base X .live p e { s with ch := { s.ch with pair_keys := k } } (forgot H)) : Waiting' X .live p e { s with ch := { s.ch with pair_keys := k } } (forgot H) := by
  refine ⟨b, ⟨w.flies.ok, fun a _ => ⟨by show H.l.n ≠ 0; omega, b.keyed a (by show H.l.n ≠ 0; omega)⟩, w.flies.echoes, w.flies.spread⟩, ⟨⟨w.waits.1.fields, ?_⟩, w.waits.2⟩, w.back, w.spread⟩
  exact w.waits.1.entries
theorem forget_shut (h : InnerAt X p s H y) (n5 : 5 ≤ H.l.n) : Reshare.forget s ⦃ r => InnerAt X p r H y ∧ ∃ k, r = { s with ch := { s.ch with pair_keys := k } } ⦄ := by
  obtain ⟨sl, t, q, K, cd, h, first, kd⟩ := h
  have el : K.l = H.l := by obtain rfl | ⟨-, rfl⟩ := cd <;> rfl
  have ff : forgot (reparts K q) = reparts (forgot H) q := by
    obtain rfl | ⟨-, rfl⟩ := cd
    · rfl
    · unfold forgot reparts
      dsimp only
      congr 1; funext j; split <;> rfl
  obtain ⟨W, -, -, -, nw⟩ := h.base
  obtain ⟨i, ec⟩ := nw (show 2 < K.l.n by rw [el]; omega)
  obtain ⟨z, ez, ⟨k, e⟩, b⟩ := spec_imp_exists (Shut.transfer (forget_put s t (alloc.vec.Vec.new U8)) (forget_spec W))
  have kp := (forget_put s s.task s.ch.tail).symm.trans ez
  rw [ez, Shut.map_ok] at kp
  have ez' : z = { s with ch := { s.ch with pair_keys := k } } := by
    have kp := Result.ok_injective kp
    obtain ⟨⟨_⟩, _⟩ := z
    simp only [put, bare, bareCh, Reshare.mk.injEq, channel.Channel.mk.injEq] at e kp ⊢
    simp_all
  rw [ez, spec_ok]
  subst ez'
  refine ⟨⟨sl, t, q, forgot H, .inr ⟨n5, rfl⟩, ?_, first, kd⟩, k, rfl⟩
  replace b := b i
  have n5' : 5 ≤ (reparts K q).l.n := by show 5 ≤ K.l.n; rw [el]; exact n5
  rw [decide_eq_false (by omega)] at b
  rw [← ff]
  cases h with
  | greet w n | deal w n | lock w n | sum w n => omega
  | test w n hk i ec e T => exact .test (Waiting'.forgot w ec i (by omega) b) n hk i ec e T
  | stored w n i ec e => exact .stored (Waiting'.forgot w ec i (by omega) b) n i ec e
end Refine.Helped.ShutMove
