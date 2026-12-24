import Refine.MoulinHelpedSealed.ChosenMoves.Inner.MoveFinish
import Refine.MoulinHelpedSealed.Keys.Inner.Whole
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # The steps of a sealed resharing after the tests of a reply -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Helped.ShutMove
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Reshare
open moulin_helped.reshare (Reshare)
open Refine.Helped.Shut (bareCh viewCh rehash shutView)
open Refine.Helped.ShutKey (host keyAfter greeting)
variable {G : Setup} (X : Tables) (p : Fixed G)
/-- The call forget returns. -/
def Safe (s : Reshare) : Prop := ∃ z, Reshare.forget s = .ok z
/-- A round past the commit point, on the code without the list. -/
def Late (H : Here G) (keep : OutputShares) (f : PostCommit G Unit) (r : Reshare.Out) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H.why) ∧ Safe r.2
  | .send y k => let H' := H.sending (y.body keep) y.echo y.lists y.spread y.step
      Key.Quiet y.step ∧ ∃ v, bytes v.val = H'.messageAt X (y.body keep) ∧
        if H'.IsLast then r.1 = .Ok (.Done none v) ∧ H.l.n = 3 ∧ H.l.party ∈ H.l.task.parties ∧ ChannelIs .live false 0 r.2.ch H'
        else r.1 = .Ok (.Send v) ∧ Holding X p r.2 H' (.late keep k)
  | .ask (.store key share) k => let H' := H.sending {} H.l.task.receivers false false .other
      key = moved p.key p.ρ ∧ k () = .send (storing' H.l.task) (afterStore p.key p.ρ) ∧ ∃ v y, r.1 = .Ok (.Done (some y) v) ∧
        bytes v.val = H'.messageAt X {} ∧ Holding X p r.2 H' (.stored keep) ∧
        ShareIs X y H.l.party { p.key with committee := p.ρ } p.new (storedAt p H (share keep))
  | _ => False
def Moved (H : Here G) (c : Broadcast G) (lst : Party G → Vals) (r : Reshare.Out) : Pos G → Prop
  | .early k _ => match k c lst with
    | .send y k' => ¬ (H.sent' y).IsLast ∧ ∃ v, r.1 = .Ok (.Send v) ∧ bytes v.val = (H.sent' y).messageAt X (y.body H.own) ∧
        Holding X p r.2 (H.sent' y) (.early k' (y.step matches .commit))
    | .done κ => κ = kept H.l.task ∧ Late X p (Reshare.passed H) (Reshare.keepAt H p.share)
        (.send (summing H.l.task H.l.party p.ρ) (afterSum H.l.task H.l.party p.key p.ρ)) r
    | _ => False
  | .late keep k => Late X p H keep (k c lst) r
  | .stored _ => r.1 = .Err .OutOfTurn ∧ Safe r.2
variable {X p} {s : Reshare} {H : Here G}
theorem safe {e} (b : Reshare.Base X .live p e s H) : Safe s := let ⟨z, ez, _⟩ := spec_imp_exists (forget_spec b); ⟨z, ez⟩
theorem Holding.base {y} (h : Holding X p s H y) : Reshare.Base X .live p (decide (H.l.n = 1)) s H ∧ H.l.n < 9 ∧ H.spread = false ∧ H.ReadsBack X ∧
    (2 < H.l.n → H.l.party ∈ H.l.task.receivers ∧ H.echo ⊆ H.l.task.receivers) := by
  cases h with
  | greet w n | deal w n | lock w n => rw [n]; exact ⟨w.base, by omega, w.spread, w.back rfl, by omega⟩
  | sum b n i q => rw [n]; exact ⟨b, by omega, q.2.1, back_of_quiet X q.1, fun _ => ⟨i, q.2.2 ▸ empty_subset _⟩⟩
  | test w n hk i ec => rw [decide_eq_false (by omega)]; exact ⟨w.base, by omega, w.spread, w.back rfl, fun _ => ⟨i, ec⟩⟩
  | stored w n i ec => rw [n]; exact ⟨w.base, by omega, w.spread, w.back rfl, fun _ => ⟨i, ec⟩⟩
theorem finish_send' [moulin_majority.Ext] {old : Bool} {s : Reshare} {m} {P : _ → Prop} (h : channel.Channel.send s.ch m ⦃ P ⦄) (hr : ∀ r, P r → r.2.round.val ≠ 4) :
    finish' old s m ⦃ r => ∃ v c, r = (.Ok (.Send v), { s with ch := c }) ∧ P (v, c) ⦄ := by
  unfold finish'
  refine spec_bind h fun ⟨v, c⟩ a => ?_
  have n : ¬ c.round = 4#usize := fun e => hr _ a (by rw [e]; rfl)
  cases old <;> simp only [uncurry_apply_pair, n, if_true, if_false, Bool.false_eq_true, bind_tc_ok, decide_false, spec_ok] <;> exact ⟨v, c, rfl, a⟩
/-- Rounds 6 to 9: the reply to list j of the test, on a channel whose hash is v. -/
theorem test_shut (hG : Laid G) {keep ds j z tt} (w : Waiting' X .live p false s H) (n : H.l.n = 3 + j) (hk : 1 ≤ j ∧ j ≤ 4) (i : H.l.party ∈ H.l.task.receivers)
    (e : s.test = some tt) (T : Tags.TagIs H.l.task (Role.live ≠ .follower) tt 7 (Reshare.heldOf ds keep) (keep .tagTest) (skip (5912, 2608) ds) (moreOf · keep) j z)
    {o x common c v a} (b1 : Reshare.Base X .live p false { s with ch := c } (rehash (H.afterAt X o x common) v)) (c0 : ChannelIs .live false 0 (viewCh c a) (H.afterAt X o x common))
    {d} (hd : LandedIs .live H.l d x common) :
    Reshare.testing (X := X.ext) { s with ch := c } d ⦃ Late X p (rehash (H.afterAt X o x common) v) keep
      (afterList p H.l.task H.l.party ds j z (H.landingAt X x common).r (H.landingAt X x common).r.list) ⦄ := by
  have k := took_afterAt X H o x common
  have kt : (rehash (H.afterAt X o x common) v).l.task = _ := k.t
  have ks : (rehash (H.afterAt X o x common) v).l.party = _ := k.party
  have kn : (rehash (H.afterAt X o x common) v).l.n = _ := k.n
  unfold Reshare.testing
  simp only [e, core.option.Option.take, uncurry_apply_pair]
  refine spec_bind (Tags.test_turn (H := H) (c := viewCh c a) (of := p.key.keyNo) (x := Reshare.heldOf ds) (more := moreOf) (stores H.l.task p.key p.ρ ds) (w.base.inTest i (by omega)) n hk
    (more_short w.base.new_ne keep) hd (o := o) c0 T) fun ⟨r, t1⟩ ⟨h1, h2, h3⟩ => ?_
  replace h3 := h3.imp (fun g : _ ∧ r = .Err (faultOf (rehash (H.afterAt X o x common) v).why) => g)
    (Or.imp id fun g => And.intro g.1 (g.2.imp fun _ g => g.imp fun _ g => And.intro g.1 (And.intro g.2.1 (And.intro (ShutKey.listed_rehash g.2.2.1 v) g.2.2.2))))
  clear c0 k
  generalize rehash (H.afterAt X o x common) v = H1 at *
  have i1 : H1.l.party ∈ H1.l.task.receivers := by rw [kt, ks]; exact i
  have ts : H1.l.task.testers ⊆ H1.l.task.receivers := (if_neg b1.new_ne).le
  dsimp only at h1 h2 h3
  obtain ⟨a1, rfl⟩ | ⟨rfl, a1, rfl⟩ | ⟨lt, m, z', a1, rfl, L, T'⟩ := h3
  all_goals
    rw [show afterList p H.l.task H.l.party ds _ z (H.landingAt X x common).r (H.landingAt X x common).r.list = _ from a1]
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq]
  · exact (spec_ok _).2 ⟨rfl, safe (b1.congr b1.ch rfl rfl rfl)⟩
  · simp only [Tags.held_spec, empty_eq, bind_tc_ok, uncurry_apply_pair, secret_deref, shared_clone]
    exact store_ok hG b1 (show H1.l.n = 8 by omega) i1 (y := Reshare.heldOf ds keep) (mp := t1.p.held) (mq := t1.q.held)
      (fun lv => by rw [h1, h2]; exact (T.brings (by simp)).choose_spec.1.held) (funext fun k => twin_ext fun b => by simp only [Reshare.heldOf, cut_side]; split <;> rfl)
      fun keys index v c' v1 v2 v3 v4 => (spec_ok _).2 ⟨rfl, by rw [kt], v, _, rfl, v1, .stored v2 (show H1.l.n = 8 by omega) i1 (Subset.refl _) rfl, v4 rfl⟩
  · rw [← kt, ← ks] at L ⊢
    rw [← kt] at T'
    refine spec_bind (b1.list rfl L) fun ⟨v, c'⟩ ⟨v1, v2⟩ => (spec_ok _).2 ⟨trivial, v, v1, Eq.mpr (@if_neg _ (_) L.2.2.2.1 _ _ _) ⟨rfl, ?_⟩⟩
    have w' := v2.tested (some t1)
    refine .test (k := j + 1) (tt := t1) (d := ds) (z := z') ?_ ?_ (by omega) ?_ ?_ rfl ?_
    exacts [w', show H1.l.n = _ by omega, i1, ts, T']
/-- The rounds past round 2, on a channel whose hash is v. -/
theorem went_shut (hG : Laid G) {y} (h : Holding X p s H y) (n0 : H.l.n ≠ 0) (o : Host) {x : Cut G} {common v : Bytes} {c : channel.Channel} {a}
    (hc : ChannelIs .live (decide (H.l.n = 1)) 0 c (rehash (H.afterAt X o x common) v)) (c0 : ChannelIs .live (decide (H.l.n = 1)) 0 (viewCh c a) (H.afterAt X o x common))
    {d : wire.Landed} (hd : Reshare.Got .live H d x common) :
    @dispatch' X.ext { s with ch := c } d ⦃ r =>
      Moved X p (rehash (H.afterAt X o x common) v) (H.landingAt X x common).r (H.landingAt X x common).lst r y ⦄ := by
  let _ := X.ext
  obtain ⟨W, n9, sp, -, nw⟩ := h.base
  have k := took_afterAt X H o x common
  have e : (H.afterAt X o x common).l.parts = H.l.parts ∧ (H.afterAt X o x common).l.start = H.l.start ∧
    (H.afterAt X o x common).l.attempts = H.l.attempts ∧ (H.afterAt X o x common).l.fast = H.l.fast := by rw [k.link]; exact ⟨rfl, rfl, rfl, rfl⟩
  have rd : c.round.val = H.l.n + 2 := by
    have : c.round.val + (H.afterAt X o x common).l.start = (H.afterAt X o x common).l.n + 1 + 0 := hc.round
    rw [e.2.1, W.plain.1, k.n] at this; exact this
  have ls : (H.landingAt X x common).lst = (H.landingAt X x common).r.list := if_neg (by simp [sp])
  have fs := fields_eq W.t W.plain.2
  have own (h1 : H.l.n ≠ 1) : (rehash (H.afterAt X o x common) v).own = H.own := by
    show (H.afterAt X o x common).own = _
    unfold Here.own; rw [(k.kept n0).1, k.dith h1, k.handed, Task.receives, if_pos W.k, if_neg h1]
  have kp (h1 : H.l.n ≠ 1) : Reshare.keepAt (rehash (H.afterAt X o x common) v) p.share = Reshare.keepAt H p.share := by
    unfold Reshare.keepAt; rw [own h1, show (rehash (H.afterAt X o x common) v).l.task = _ from k.t, show (rehash (H.afterAt X o x common) v).l.party = _ from k.party]
  have kt : (rehash (H.afterAt X o x common) v).l.task = _ := k.t
  have ks : (rehash (H.afterAt X o x common) v).l.party = _ := k.party
  have kn : (rehash (H.afterAt X o x common) v).l.n = _ := k.n
  have kh : (rehash (H.afterAt X o x common) v).handed = _ := k.handed
  have kk : (rehash (H.afterAt X o x common) v).named = _ := (k.kept n0).1
  have ky : (rehash (H.afterAt X o x common) v).keys = _ := (k.kept n0).2.1
  have B : Reshare.Base X .live p (decide (H.l.n = 1)) { s with ch := c } (rehash (H.afterAt X o x common) v) :=
    ⟨kt.trans W.t, hc, by rw [kt, show (rehash (H.afterAt X o x common) v).l.parts = _ from e.1]; exact W.task,
      ⟨e.2.1.trans W.plain.1, e.2.2.1.trans W.plain.2⟩, W.next, .inl rfl,
      fun a j hj ne _ => by rw [kt] at hj; rw [ks] at ne; rw [ky]; exact W.keys a j hj ne (.inl n0),
      fun a b => by rw [kt, ks] at b; rw [ky, ks]; exact W.own a b, e.2.2.2.trans W.long⟩
  have NN (N : H.Named X) : (rehash (H.afterAt X o x common) v).Named X := N.afterAt (x := x) (common := common) n0 o
  have G1 (hn : H.l.n ≠ 3) : LandedIs .live H.l d x common := (if_neg hn).mp hd
  clear k e own ky
  generalize hH : rehash (H.afterAt X o x common) v = H1 at *
  unfold dispatch'
  refine spec_bind hc.group.olds_spec fun ov eo => spec_bind (hc.among (ls := H1.l.task.partyList) (fun _ u => List.mem_append_left _ u) (ps := ov.deref)
    (by rw [deref_val]; exact eo)) fun old eold => ?_
  cases h with
  | greet w n g a => exact absurd n n0
  | deal w n N ow a =>
    simp only [rd, n]
    have b1 := B
    rw [n] at b1
    have N1 := NN N
    have o1 := ow.congr kt ks kk
    have n2 : H1.l.n = 2 := by omega
    refine spec_bind (taken_ok b1 (fun _ => N1) o1 (G1 (by omega)) kt.symm ks.symm (by rw [fs, n]; rfl) (by rw [kh, Task.receives, if_pos w.base.k, if_pos n]; rfl) old eold) fun hv ha => ?_
    have b2 : Reshare.Base X .live p false { s with ch := { c with session_keys := alloc.vec.Vec.new U8 }, held := hv } H1 := b1.congr b1.ch.erase rfl rfl rfl
    have f : H1.l.fields = [.echo "dealt" (partyList H1.l.task) (partyList H1.l.task)] := by rw [fields_eq b2.t b2.plain.2, n2]; rfl
    refine dealt_ok b2 n2 fun m hm => spec_mono (finish_send' (b2.send plain_lock (by omega) (fun g hg _ => by
        rw [f, List.mem_singleton] at hg; subst hg; exact ⟨by omega, fun j hj => mem_union.2 (mem_partiesOf.1 hj)⟩)
      (fun _ => sized_of_values fun g hg => by rw [fields_sending plain_lock, f, List.mem_singleton] at hg; subst hg; simp) (fun _ => back_of_quiet X rfl) hm)
      fun r u => by have := u.2.base.round; simp only [Here.sending, Here.staged] at this; omega) ?_
    rintro _ ⟨v, c', rfl, v1, v2⟩
    rw [← kt]
    refine ⟨not_last b2 plain_lock (.inr (by simp [f])) (by simp only [f, List.mem_singleton]; rintro _ _ _ _ _ ⟨⟩; exact b2.ch.member), v, rfl, v1,
      .lock v2 n2 (N1.congr rfl rfl rfl rfl rfl rfl) o1 (fun u => ?_) fun u => (if_neg u).mp ha⟩
    have e : hv = s.held := (if_pos u).mp ha
    exact e ▸ a (by rw [← kt, ← ks]; exact u)
  | lock w n N ow a b =>
    simp only [rd, n]
    have b1 := B
    rw [n] at b1
    have n3 : H1.l.n = 3 := by omega
    rw [← kp (by omega), ← kt, ← ks] at b
    generalize hy : (summing H1.l.task H1.l.party p.ρ).body (Reshare.keepAt H1 p.share) = y
    refine spec_bind (sums_ok b1 (fun _ => NN N) n3 (ow.congr kt ks kk) (fun u => a (by rw [← kt, ← ks]; exact u)) b
      (l := ((Reshare.passed H1).sending y ∅ false false .other).l) rfl) fun m ⟨c₀, c₁, e₀, e₁, m1, m2, m3, m4⟩ => ?_
    have b2 := b1.passed
    have f : ((Reshare.passed H1).sending y ∅ false false .other).l.fields = [.sum (partyList H1.l.task) (formA ++ formB)] := by
      show H1.l.fields = _; rw [fields_eq b1.t b1.plain.2, n3]; rfl
    have cs := b2.ch.sending y ∅ false false .other
    unfold finish'
    refine spec_bind (cs.send_split slimA slimB m1 m2 m3 fun r => ?_) fun ⟨v, c2⟩ ⟨v1, v2⟩ => ?_
    · have := m4 rfl
      show if H1.l.party ∈ H1.l.task.parties then _ else _
      split_ifs at this ⊢ <;> rw [← bytes_length, this, Byte.pack_length]
    dsimp only at v1 v2
    have r4 : c2.round = 4#usize := UScalar.eq_of_val_eq (by rw [v2]; exact rd.trans (by rw [n]; rfl))
    have b3 : Reshare.Base X .live p false { s with ch := c2 } ((Reshare.passed H1).sending y ∅ false false .other) :=
      ⟨b2.t, v2 ▸ cs.fields _ _, b2.task, b2.plain, b2.next, b2.who, b2.keys, b2.own, b2.long⟩
    have sent : bytes v.val = ((Reshare.passed H1).sending y ∅ false false .other).messageAt X y := by
      have := m4 rfl
      rw [v1, if_neg (by simp), Here.messageAt, f, List.filter_cons_of_pos (by exact decide_eq_true b1.ch.member)]
      simp only [List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Here.tagsAt, Here.entryAt, ← hy]
      refine Eq.trans ?_ (if_neg b1.new_ne).symm
      show (if H1.l.party ∈ H1.l.task.parties then _ else _) = if H1.l.party ∈ H1.l.task.parties then _ else _
      split_ifs at this ⊢ <;> exact this
    simp only [uncurry_apply_pair]
    rw [show (if old = true then ok (c2, decide (c2.round = 4#usize)) else ok (c2, false) : Result _) = ok (c2, old) by cases old <;> simp [r4]]
    simp only [uncurry_apply_pair, bind_tc_ok]
    have last : ((Reshare.passed H1).sending y ∅ false false .other).IsLast ↔ H1.l.party ∈ H1.l.task.parties := by
      unfold Here.IsLast; rw [f]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [if_neg (by simpa using b3.long), if_neg b3.new_ne]; exact decide_eq_true_iff
    show spec _ fun r => kept H.l.task = kept H1.l.task ∧ _
    by_cases u : H1.l.party ∈ H1.l.task.parties
    · rw [if_pos (by simp [eold, mem_olds, u])]
      simp only [close_eq, deal_none, bind_tc_ok, spec_ok]
      refine ⟨by rw [kt], trivial, v, hy ▸ sent, ?_⟩
      exact Eq.mpr (@if_pos _ (_) (hy ▸ last.2 u) _ _ _) ⟨rfl, n3, u, hy ▸ b3.ch.fields _ _⟩
    · rw [if_neg (by simp [eold, mem_olds, u])]
      have i := b1.side.resolve_left u
      refine (spec_ok _).2 ⟨by rw [kt], trivial, v, hy ▸ sent, Eq.mpr (@if_neg _ (_) (hy ▸ mt last.1 u) _ _ _) ⟨rfl, ?_⟩⟩
      subst hy
      exact .sum b3 n3 i ⟨rfl, rfl, rfl⟩ (by rw [v2]; exact m3) (b u)
  | @sum keep b n i q f m =>
    simp only [rd, n]
    have b1 := B
    rw [n] at b1
    obtain ⟨D, pv, hx⟩ := (if_pos n).mp hd
    rw [← kt, ← ks] at i ⊢
    refine spec_bind (tested_ok b1 m D (A := partyList H.l.task) (by rw [fs, n]; rfl) hx (H.linkAt X x common) { pk := fun _ => [] } (H.auditAt X x) common i (show H1.l.n = 4 by omega))
      fun ⟨ms, s2⟩ ⟨tt, e, L, T⟩ => ?_
    dsimp only at e L T
    have b2 : Reshare.Base X .live p false s2 H1 := by rw [e]; exact b1.congr b1.ch rfl rfl rfl
    refine spec_mono (finish_send' (b2.list rfl L) fun r u => by have := u.2.base.round; simp only [Here.sending, Here.staged] at this; omega) ?_
    rintro _ ⟨v, c', rfl, v1, v2⟩
    show Late X p H1 keep (afterSum _ _ _ _ _ _) _
    rw [afterSum, if_pos i, Reshare.tested, Tags.tagTest_eq]
    refine ⟨trivial, v, v1, Eq.mpr (@if_neg _ (_) L.2.2.2.1 _ _ _) ⟨rfl, ?_⟩⟩
    exact .test (k := 1) v2 (show H1.l.n = _ by omega) (by omega) i (by show H1.l.task.testers ⊆ H1.l.task.receivers; exact (if_neg b2.new_ne).le) (by rw [e]) T
  | test w n hk i ec e T =>
    have b1 := B
    rw [decide_eq_false (by omega)] at b1 c0
    obtain ⟨j, ej⟩ : ∃ j, c.round.val = j + 6 := ⟨c.round.val - 6, by omega⟩
    rw [ej]
    show spec (Reshare.testing (X := X.ext) _ d) (Late X p H1 _ (afterList p _ _ _ _ _ _ _))
    rw [ls, ← hH]
    exact test_shut hG w n hk i e T (hH ▸ b1) c0 (G1 (by omega))
  | stored w n i ec e =>
    simp only [rd, n]
    show spec (Reshare.testing (X := X.ext) _ d) _
    unfold Reshare.testing
    simp only [e, core.option.Option.take, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, safe (B.congr B.ch rfl rfl rfl)⟩
end Refine.Helped.ShutMove
