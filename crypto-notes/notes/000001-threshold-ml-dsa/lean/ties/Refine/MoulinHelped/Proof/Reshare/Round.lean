import Refine.MoulinHelped.Proof.Reshare.Last
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # One round of resharing, for a party and for the coordinator's follower -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Helped.Reshare
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open moulin_helped.reshare (Reshare)
variable {G : Setup} (X : Tables) (role : Role) (p : Fixed G)

/-- Where the steps stand: before the commit point, after it, or after the store. -/
inductive Pos (G : Setup) | early (k : EarlyRest G) (lock : Bool) | late (keep : OutputShares) (k : LateRest G) | stored (keep : OutputShares)
/-- The steps after list k of the test on the sums d. -/
abbrev afterList (t : MoulinHelped.Task G) (i : Party G) (d : Vals) (k : ℕ) (z : List Vals) : LateRest G :=
  Tags.testRest t i p.key.keyNo 7 (heldOf d) (skip (5912, 2608) d) moreOf (stores t p.key p.ρ d) (4 - k) z
/-- The code waits in the state H, and the steps go on as the position says. From round 4 on, old keys are erased. -/
inductive At (s : Reshare) (H : Here G) : Pos G → Prop
  | greet (w : Waiting' X role p false s H) (n : H.l.n = 0) (g : role = .live → GreetingIs s.greeting p.kem H) (a : Shares p s H) :
      At s H (.early (afterGreet H.l.task H.l.party) false)
  | deal (w : Waiting' X role p true s H) (n : H.l.n = 1) (N : role = .live → H.Named X) (o : OwnIs role H true s.own) (a : Shares p s H) :
      At s H (.early (afterDeal H.l.task) false)
  | lock (w : Waiting' X role p false s H) (n : H.l.n = 2) (N : role = .live → H.Named X) (o : OwnIs role H true s.own) (a : Shares p s H)
      (b : H.l.party ∉ H.l.task.parties → Masks role s (keepAt H p.share)) : At s H (.early (afterLock H.l.task) true)
  | sum {keep} (b : Base X role p false s (forgot H)) (n : H.l.n = 3) (i : H.l.party ∈ H.l.task.receivers) (q : H.lists = false ∧ H.spread = false)
      (f : List.Forall₂ (FieldIs H.l) s.ch.fields.val (twoSums H.l.task formA formB)) (m : Masks role s keep) :
      At s H (.late keep (afterSum H.l.task H.l.party p.key p.ρ))
  | test {keep d k z tt} (w : Waiting' X role p false s (forgot H)) (n : H.l.n = 3 + k) (hk : 1 ≤ k ∧ k ≤ 4) (i : H.l.party ∈ H.l.task.receivers)
      (ec : H.echo ⊆ H.l.task.receivers) (e : s.test = some tt) (T : Tags.TagIs H.l.task (role ≠ .follower) tt 7 (heldOf d keep) (keep .tagTest) (skip (5912, 2608) d)
        (moreOf · keep) k z) : At s H (.late keep (afterList p H.l.task H.l.party d k z))
  | stored {keep} (w : Waiting' X role p false s (forgot H)) (n : H.l.n = 8) (i : H.l.party ∈ H.l.task.receivers) (ec : H.echo ⊆ H.l.task.receivers) (e : s.test = none) :
      At s H (.stored keep)
abbrev Out := core.result.Result (moulin_majority.Step (Option committee.Share)) Abort × Reshare
/-- What a round gives where the steps past the commit point go on as f in the state H. -/
def WentLate (H : Here G) (keep : OutputShares) (f : PostCommit G Unit) (r : Out) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H.why) ∧ Closed r.2.ch
  | .send y k => let H' := H.sending (y.body keep) y.echo y.lists y.spread y.step
      (y.step matches .commit) = false ∧ (∀ c, y.step ≠ .testValue c) ∧ ∃ v, bytes v.val = sentAt X role H' (y.body keep) ∧
        if H'.IsLast then r.1 = .Ok (.Done none v) ∧ Closed r.2.ch ∧ role = .live else r.1 = .Ok (.Send v) ∧ At X role p r.2 H' (.late keep k)
  | .ask (.store key share) k => let H' := H.sending {} H.l.task.receivers false false .other
      key = moved p.key p.ρ ∧ k () = .send (storing' H.l.task) (afterStore p.key p.ρ) ∧ ¬ H'.IsLast ∧ ∃ v y, r.1 = .Ok (.Done (some y) v) ∧
        bytes v.val = sentAt X role H' {} ∧ At X role p r.2 H' (.stored keep) ∧ SharedIs (G := G) X y.public H.l.digest key p.new ∧
        (role = .live → ShareIs X y H.l.party { p.key with committee := p.ρ } p.new (storedAt p H (share keep)))
  | _ => False
/-- What a round gives in the state H, which has taken the values c and lst. -/
def Went (H : Here G) (c : Broadcast G) (lst : Party G → Vals) (r : Out) : Pos G → Prop
  | .early k _ => match k c lst with
    | .send y k' => ¬ (H.sent' y).IsLast ∧ ∃ v, r.1 = .Ok (.Send v) ∧ bytes v.val = sentAt X role (H.sent' y) (y.body H.own) ∧
        At X role p r.2 (H.sent' y) (.early k' (y.step matches .commit))
    | .done κ => κ = kept H.l.task ∧ WentLate X role p (passed H) (keepAt H p.share) (.send (summing H.l.task H.l.party p.ρ) (afterSum H.l.task H.l.party p.key p.ρ)) r
    | _ => False
  | .late keep k => WentLate X role p H keep (k c lst) r
  | .stored _ => r.1 = .Err .OutOfTurn ∧ Closed r.2.ch
/-- The state that the code's channel holds. -/
def coded (H : Here G) : Here G := if H.l.n ≤ 2 then H else forgot H
/-- The code's reply d holds the pieces x. -/
def Got (H : Here G) (d : wire.Landed) (x : Cut G) (common : Bytes) : Prop :=
  if H.l.n = 3 then SplitIs H.l d formA formB common ∧ ∃ pv, H.l.cut common pv = some x else LandedIs role H.l d x common
section
variable [moulin_majority.Ext]
def land (s : Reshare) (y : Slice U8) := if s.ch.round = 1#usize then channel.Channel.open s.ch s.task y else channel.Channel.take s.ch y
/-- The message leaves. In round 4 keys are erased, and an old party ends. -/
def finish (old : Bool) (s : Reshare) (m : alloc.vec.Vec wire.Field × alloc.vec.Vec (secret.Secret (alloc.vec.Vec U8))) : Result Out := do
  let (v, c2) ← channel.Channel.send s.ch m
  let (c3, leaves) ← if old then ok (c2, decide (c2.round = 4#usize)) else ok (c2, false)
  let s1 ← if c3.round = 4#usize then if s.task.sealed then ok { s with ch := c3 } else Reshare.forget { s with ch := c3 } else ok { s with ch := c3 }
  if leaves then do
    let c4 ← channel.Channel.close s1.ch
    let a ← deal.none
    let b ← deal.none
    ok (.Ok (.Done none v), { s1 with ch := c4, own := b, held := a })
  else ok (.Ok (.Send v), s1)
/-- The part of round that follows the tests of the reply. -/
def dispatch (s : Reshare) (d : wire.Landed) : Result Out := do
  let v ← group.Group.olds s.ch.group
  let old ← channel.Channel.among s.ch v.deref
  match s.ch.round.val with
  | 2 => do
    let (g, g1) ← core.mem.take pairs.Greeting.Insts.CoreDefaultDefault s.greeting
    let (r1, c1) ← pairs.Greeting.finish g s.ch s.task d
    match r1 with
    | .Ok _ => do
      let (own, sent) ← deal.Deal.send theDeal c1
      let f ← deal.Deal.field theDeal c1.group
      let m ← channel.single f sent
      finish old { s with ch := c1, greeting := g1, own := own } m
    | .Err e => ok (.Err e, { s with ch := c1, greeting := g1 })
  | 3 => do
    let a ← if old then ok s.held else deal.Deal.take theDeal s.ch s.own d 0#usize
    let c1 := { s.ch with session_keys := alloc.vec.Vec.new U8 }
    let i ← group.Group.size c1.group
    let all ← group.span 0#usize i
    let f ← wire.Field.new c1.group .Echo (Array.make 5#usize [100#u8, 101#u8, 97#u8, 108#u8, 116#u8]).to_slice all.deref all.deref
      (Std.Array.empty pack.Vector).to_slice
    let m ← channel.single f (alloc.vec.Vec.new U8)
    finish old { s with ch := c1, held := a } m
  | 4 => Reshare.sums s >>= finish old s
  | 5 => Reshare.start_test s d >>= fun r => finish old r.2 r.1
  | _ => Reshare.testing s d
theorem round_eq (s : Reshare) (y : Slice U8) : Reshare.round s y = (do
    let r ← land s y
    match r.1 with | .Ok d => dispatch { s with ch := r.2 } d | .Err e => ok (.Err e, { s with ch := r.2 })) := by
  unfold Reshare.round land
  split <;> refine congrArg _ (funext fun ⟨r, c⟩ => ?_) <;> cases r <;>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq, dispatch, deal_eq, erase_eq, empty_eq, Std.lift] <;>
    refine congrArg _ (funext fun v => congrArg _ (funext fun old => ?_)) <;> generalize c.round.val = n <;>
    rcases n with _ | _ | _ | _ | _ | _ | n <;> (try rfl) <;>
    refine congrArg (fun f => core.mem.take pairs.Greeting.Insts.CoreDefaultDefault s.greeting >>= f) (funext fun ⟨g, g1⟩ =>
      congrArg (fun f => pairs.Greeting.finish g c s.task _ >>= f) (funext fun ⟨r, c1⟩ => ?_)) <;>
    cases r <;> simp only [uncurry_apply_pair, bind_tc_ok, residual_eq] <;> rfl
theorem finish_send {old : Bool} {s : Reshare} {m} {P : _ → Prop} (h : channel.Channel.send s.ch m ⦃ P ⦄) (hr : ∀ r, P r → r.2.round.val ≠ 4) :
    finish old s m ⦃ r => ∃ v c, r = (.Ok (.Send v), { s with ch := c }) ∧ P (v, c) ⦄ := by
  unfold finish
  refine spec_bind h fun ⟨v, c⟩ a => ?_
  have n : ¬ c.round = 4#usize := fun e => hr _ a (by rw [e]; rfl)
  cases old <;> simp only [uncurry_apply_pair, n, if_true, if_false, Bool.false_eq_true, bind_tc_ok, decide_false, spec_ok] <;> exact ⟨v, c, rfl, a⟩
end

variable {X role p} {s : Reshare} {H : Here G}
theorem At.base {x} (h : At X role p s H x) : Base X role p (decide (H.l.n = 1)) s (coded H) ∧ H.l.n < 9 ∧ H.spread = false ∧
    (role = .live → H.ReadsBack X) ∧ (2 < H.l.n → H.l.party ∈ H.l.task.receivers) := by
  unfold coded
  cases h with
  | greet w n | deal w n | lock w n => rw [n]; exact ⟨w.base, by omega, w.spread, w.back, by omega⟩
  | sum b n i q => rw [n]; exact ⟨b, by omega, q.2, fun _ => back_of_quiet X q.1, fun _ => i⟩
  | test w n hk i => rw [if_neg (by omega), decide_eq_false (by omega)]; exact ⟨w.base, by omega, w.spread, w.back, fun _ => i⟩
  | stored w n i => rw [n]; exact ⟨w.base, by omega, w.spread, w.back, fun _ => i⟩
theorem not_last {early} (h : Base X role p early s H) {b e l st} (hs : ∀ y, st ≠ .testValue y) (hn : H.l.party ∈ H.l.task.receivers ∨ ∀ s F, .sum s F ∉ H.l.fields)
    (hf : ∀ w by' to' F m, Field.echo w by' to' F m ∈ H.l.fields → H.l.party ∈ to') : ¬ (H.sending b e l false st).IsLast := by
  unfold Here.IsLast
  rw [fields_sending hs, List.any_eq_true]
  rintro ⟨g, hg, u⟩
  cases g <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at u
  · have : (H.sending b e l false st).l.fast = false := h.long
    rw [if_neg (by simp [this]), if_neg (show ¬ (H.sending b e l false st).l.task.receivers = ∅ from h.new_ne)] at u
    exact hn.elim (h.apart (of_decide_eq_true u)) fun a => a _ _ hg
  · exact u.1 (hf _ _ _ _ _ hg)
  · exact u h.plain.2
theorem among_new {early} (h : Base X role p early s H) (hn : 3 ≤ H.l.n) : AmongNew H := by
  intro f hf
  rw [fields_eq h.t h.plain.2] at hf
  by_cases c : H.l.n < 9
  · generalize H.l.n = n at *
    interval_cases n <;> simp [tagTestRounds] at hf <;> subst hf <;> simp
  · rw [List.getD_eq_default _ _ (by simp [tagTestRounds]; omega)] at hf; cases hf
theorem Waiting'.tested {e} (w : Waiting' X role p e s H) (tt) : Waiting' X role p e { s with test := tt } H :=
  ⟨w.base.congr w.base.ch rfl rfl rfl, w.flies, w.waits, w.back, w.spread⟩
theorem sent_erased {e} (b : Base X role p e s (forgot H)) (i : H.l.party ∈ H.l.task.receivers) (n : 3 ≤ H.l.n) (y ec li st) (hs : ∀ y, st ≠ Step.testValue y) :
    sentAt X role ((forgot H).sending y ec li false st) y = sentAt X role (H.sending y ec li false st) y :=
  sent_forgot (H := H.sending y ec li false st) (disjoint_old_new b.sound.task) i (fun f hf => among_new b n f (by rwa [fields_sending hs] at hf)) y
/-- Rounds 6 to 9: the reply to list j of the test. -/
theorem went_test (hG : Laid G) {keep ds j z tt} (w : Waiting' X role p false s (forgot H)) (n : H.l.n = 3 + j) (hk : 1 ≤ j ∧ j ≤ 4) (i : H.l.party ∈ H.l.task.receivers)
    (e : s.test = some tt) (T : Tags.TagIs H.l.task (role ≠ .follower) tt 7 (heldOf ds keep) (keep .tagTest) (skip (5912, 2608) ds) (moreOf · keep) j z)
    {o x common c} (b1 : Base X role p false { s with ch := c } (forgot (H.afterAt X o x common))) (cl : Closed c) {d} (hd : LandedIs role H.l d x common) :
    Reshare.testing (X := X.ext) { s with ch := c } d ⦃ WentLate X role p (H.afterAt X o x common) keep
      (afterList p H.l.task H.l.party ds j z (H.landingAt X x common).r (H.landingAt X x common).r.list) ⦄ := by
  have k := took_afterAt X H o x common
  have kt := k.t; have ks := k.party; have kn := k.n
  have tn := after_forgot (X := X) (H := H) (o := o) (x := x) (c := common)
  generalize H.afterAt X o x common = H1 at *
  have i1 : H1.l.party ∈ H1.l.task.receivers := by rw [kt, ks]; exact i
  have ts : H1.l.task.testers ⊆ H1.l.task.receivers := (if_neg b1.new_ne).le
  unfold Reshare.testing
  simp only [e, core.option.Option.take, uncurry_apply_pair]
  refine spec_bind (Tags.test_turn (H := forgot H) (of := p.key.keyNo) (x := heldOf ds) (more := moreOf) (stores (forgot H).l.task p.key p.ρ ds) (w.base.inTest i (by show H.l.n ≠ 0; omega)) n hk
    (more_short w.base.new_ne keep) hd (o := o) (tn (by omega) ▸ b1.ch) T) fun ⟨r, t1⟩ ⟨h1, h2, h3⟩ => ?_
  rw [tn (by omega)] at h3
  dsimp only at h1 h2 h3
  obtain ⟨a1, rfl⟩ | ⟨rfl, a1, rfl⟩ | ⟨lt, m, z', a1, rfl, L, T'⟩ := h3
  all_goals
    rw [show afterList p H.l.task H.l.party ds _ z (H.landingAt X x common).r (H.landingAt X x common).r.list = _ from a1]
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq]
  · exact (spec_ok _).2 ⟨rfl, cl⟩
  · simp only [Tags.held_spec, empty_eq, bind_tc_ok, uncurry_apply_pair, secret_deref, shared_clone]
    have f8 : H1.l.fields = [.echo "stored" H1.l.task.receiverList H1.l.task.receiverList] := by rw [fields_eq (l := H1.l) b1.t b1.plain.2, show H1.l.n = 8 by omega]; rfl
    have nl : ¬ (H1.sending {} H1.l.task.receivers false false .other).IsLast := by
      unfold Here.IsLast
      rw [fields_sending plain_other, f8, List.any_cons, List.any_nil, Bool.or_false]
      exact fun u => (of_decide_eq_true u).1 (mem_news.2 i1)
    exact store_ok hG b1 (show H1.l.n = 8 by omega) i1 (y := heldOf ds keep) (mp := t1.p.held) (mq := t1.q.held)
      (fun lv => by rw [h1, h2]; exact (T.brings (by simp [lv])).choose_spec.1.held) (funext fun k => twin_ext fun b => by simp only [heldOf, cut_side]; split <;> rfl)
      fun keys index v c' v1 v2 v3 v4 => (spec_ok _).2 ⟨rfl, by rw [kt]; rfl, nl, v, _, rfl,
        v1.trans (sent_erased b1 i1 (by omega) _ _ _ _ plain_other), .stored v2 (show H1.l.n = 8 by omega) i1 (Subset.refl _) rfl, v3, fun lv => storedAt_forgot b1 i1 _ ▸ v4 lv⟩
  · rw [show (forgot H).l.task = H1.l.task from kt.symm, show (forgot H).l.party = H1.l.party from ks.symm] at *
    refine spec_bind (b1.list rfl L) fun ⟨v, c'⟩ ⟨v1, v2⟩ => (spec_ok _).2 ⟨rfl, nofun, v, v1.trans (sent_erased b1 i1 (by omega) _ _ _ _ nofun),
      Eq.mpr (@if_neg _ (_) L.2.2.2.1 _ _ _) ⟨rfl, ?_⟩⟩
    have w' := v2.tested (some t1)
    refine .test (k := j + 1) (tt := t1) (d := ds) (z := z') ?_ ?_ (by omega) ?_ ?_ rfl ?_
    exacts [w', show H1.l.n = _ by omega, i1, ts, T']
theorem went (hG : Laid G) {y} (h : At X role p s H y) {o : Host} (ho : role = .live → o.seed = p.kem) {x : Cut G} {common : Bytes} {c : channel.Channel}
    (hc : ChannelIs role (decide (H.l.n = 1)) 0 c { coded H with l := H.linkAt X x common }) (cl : Closed c) {d : wire.Landed} (hd : Got role H d x common) :
    @dispatch X.ext { s with ch := c } d ⦃ r =>
      Went X role p (H.afterAt X o x common) (H.landingAt X x common).r (H.landingAt X x common).lst r y ⦄ := by
  let _ := X.ext
  obtain ⟨W, n9, sp, -, nw⟩ := h.base
  have k := took_afterAt X H o x common
  have ct : (coded H).l = H.l := by unfold coded; split <;> rfl
  have rd : c.round.val = H.l.n + 2 := by
    have := hc.round; rw [show (H.linkAt X x common).start = 0 from (ct ▸ W.plain.1 : H.l.start = 0)] at this; exact this
  have ls : (H.landingAt X x common).lst = (H.landingAt X x common).r.list := if_neg (by simp [sp])
  have fs := fields_eq (l := H.l) (ct ▸ W.t) (ct ▸ W.plain.2)
  have own (h0 : H.l.n ≠ 0) (h1 : H.l.n ≠ 1) : (H.afterAt X o x common).own = H.own := by
    unfold Here.own; rw [(k.kept h0).1, k.dith h1, k.handed, Task.receives, if_pos (ct ▸ W.k), if_neg h1]
  have kp (h0 : H.l.n ≠ 0) (h1 : H.l.n ≠ 1) : keepAt (H.afterAt X o x common) p.share = keepAt H p.share := by
    unfold keepAt; rw [own h0 h1, k.t, k.party]
  have kt := k.t; have ks := k.party; have kn := k.n; have kh := k.handed
  have kk := fun a => (k.kept a).1
  have B (hn : H.l.n ≠ 0) : Base X role p (decide (H.l.n = 1)) { s with ch := c } (if H.l.n ≤ 2 then H.afterAt X o x common else forgot (H.afterAt X o x common)) := by
    unfold coded at W hc
    split_ifs at W hc ⊢
    exacts [W.after hn hc o, after_forgot (X := X) hn o x common ▸ W.after (H := forgot H) hn hc o]
  have NN (hn : H.l.n ≠ 0) (N : role = .live → H.Named X) (a : role = .live) := (N a).afterAt (x := x) (common := common) hn o
  have G1 (hn : H.l.n ≠ 3) : LandedIs role H.l d x common := (if_neg hn).mp hd
  generalize hH : H.afterAt X o x common = H1 at *
  have quiet {e} {s'} (b : Base X role p e s' H1) (y ec li st) (hs : ∀ y, st ≠ Step.testValue y) (n : H1.l.n = 1 ∨ H1.l.n = 2) :
      role ≠ .follower → (H1.sending y ec li false st).Sized X := fun _ => sized_of_values fun f hf => by
    rw [fields_sending hs, fields_eq b.t b.plain.2] at hf
    rcases n with n | n <;> rw [n] at hf <;> simp at hf <;> subst hf <;> simp
  unfold dispatch
  refine spec_bind hc.group.olds_spec fun ov eo => spec_bind (hc.among (ls := H.l.task.partyList) (fun _ u => List.mem_append_left _ u) (ps := ov.deref)
    (by rw [deref_val]; exact eo)) fun old eold => ?_
  replace eold : old = decide (role ≠ .follower ∧ H1.l.party ∈ H1.l.task.partyList) := by rw [kt, ks]; exact eold
  cases h with
  | greet w n g a =>
    simp only [rd, n, core.mem.take, pairs.Greeting.Insts.CoreDefaultDefault.default, secret_new, empty_eq, bind_tc_ok, uncurry_apply_pair]
    obtain ⟨pv, hx, -⟩ := (G1 (by omega)).cut
    rw [coded, if_pos (by omega), n] at hc
    refine spec_bind (greeting_finish X (by rcases w.base.who with a | a <;> simp [a]) w.base.task w.base.attempts n w.base.plain.2 (h := o) (fun lv => ho lv ▸ g lv)
      (fun a j hj ne u e => by have := w.base.keys a j hj ne (.inr u); rw [e] at this; cases this) hc (G1 (by omega))) fun ⟨r, c1⟩ ⟨r1, r2, _⟩ => ?_
    dsimp only at r1 r2
    subst r1
    have b (g own) : Base X role p true { s with ch := c1, greeting := g, own := own } H1 := hH ▸ w.base.opened n hx o r2 rfl rfl
    have N : role = .live → H1.Named X := fun _ => hH ▸ named_first w.base.sound n o
    have n1 : H1.l.n = 1 := by omega
    have f : H1.l.fields = [.deal true] := by rw [fields_eq (b s.greeting s.own).t (b s.greeting s.own).plain.2, n1]; rfl
    simp only [uncurry_apply_pair]
    refine deal_ok (b s.greeting s.own) n1 N fun ow m o1 hm => spec_mono (finish_send ((b _ ow).send plain_other (by omega) (by simp [f, isTagged])
      (quiet (b s.greeting ow) _ _ _ _ plain_other (.inl n1)) (fun _ => back_of_quiet X rfl) hm) fun r u => by have := u.2.base.round; simp only [Here.sending, Here.staged] at this; omega) ?_
    rintro _ ⟨v, c', rfl, v1, v2⟩
    rw [← kt, ← ks]
    exact ⟨not_last (b s.greeting ow) plain_other (.inr (by simp [f])) (by simp [f]), v, rfl, v1, .deal v2 n1 (fun a => (N a).congr rfl rfl rfl rfl rfl rfl) o1
      fun u => a (by rw [← kt, ← ks]; exact u)⟩
  | deal w n N ow a =>
    simp only [rd, n]
    have b1 := B (by omega)
    rw [if_pos (by omega), n] at b1
    have N1 := NN (by omega) N
    have o1 := ow.congr kt ks (kk (by omega))
    have n2 : H1.l.n = 2 := by omega
    refine spec_bind (taken_ok b1 N1 o1 (G1 (by omega)) kt.symm ks.symm (by rw [fs, n]; rfl) (by rw [kh, Task.receives, if_pos w.base.k, if_pos n]; rfl) old eold) fun hv ha => ?_
    have b2 : Base X role p false { s with ch := { c with session_keys := alloc.vec.Vec.new U8 }, held := hv } H1 := b1.congr b1.ch.erase rfl rfl rfl
    have f : H1.l.fields = [.echo "dealt" (partyList H1.l.task) (partyList H1.l.task)] := by rw [fields_eq b2.t b2.plain.2, n2]; rfl
    refine dealt_ok b2 n2 fun m hm => spec_mono (finish_send (b2.send plain_lock (by omega) (fun g hg _ => by
        rw [f, List.mem_singleton] at hg; subst hg; exact ⟨by omega, fun j hj => mem_union.2 (mem_partiesOf.1 hj)⟩)
      (quiet b2 _ _ _ _ plain_lock (.inr n2)) (fun _ => back_of_quiet X rfl) hm) fun r u => by have := u.2.base.round; simp only [Here.sending, Here.staged] at this; omega) ?_
    rintro _ ⟨v, c', rfl, v1, v2⟩
    rw [← kt]
    refine ⟨not_last b2 plain_lock (.inr (by simp [f])) (by simp only [f, List.mem_singleton]; rintro _ _ _ _ _ ⟨⟩; exact b2.ch.member), v, rfl, v1,
      .lock v2 n2 (fun a => (N1 a).congr rfl rfl rfl rfl rfl rfl) o1 (fun u => ?_) fun u => (if_neg u).mp ha⟩
    have e : hv = s.held := (if_pos u).mp ha
    exact e ▸ a (by rw [← kt, ← ks]; exact u)
  | lock w n N ow a b =>
    simp only [rd, n]
    have b1 := B (by omega)
    rw [if_pos (by omega), n] at b1
    have n3 : H1.l.n = 3 := by omega
    rw [← kp (by omega) (by omega), ← kt, ← ks] at b
    generalize hy : (summing H1.l.task H1.l.party p.ρ).body (keepAt H1 p.share) = y
    refine spec_bind (sums_ok b1 (NN (by omega) N) n3 (ow.congr kt ks (kk (by omega))) (fun u => a (by rw [← kt, ← ks]; exact u)) b
      (l := ((passed H1).sending y ∅ false false .other).l) rfl) fun m ⟨c₀, c₁, e₀, e₁, m1, m2, m3, m4⟩ => ?_
    have b2 := b1.passed
    have f : ((passed H1).sending y ∅ false false .other).l.fields = [.sum (partyList H1.l.task) (formA ++ formB)] := by
      show H1.l.fields = _; rw [fields_eq b1.t b1.plain.2, n3]; rfl
    have cs := b2.ch.sending y ∅ false false .other
    unfold finish
    refine spec_bind (cs.send_split slimA slimB m1 m2 m3 fun r => ?_) fun ⟨v, c2⟩ ⟨v1, v2⟩ => ?_
    · have := m4 (b1.live r)
      show if H1.l.party ∈ H1.l.task.parties then _ else _
      split_ifs at this ⊢ <;> rw [← bytes_length, this, Byte.pack_length]
    dsimp only at v1 v2
    have r4 : c2.round = 4#usize := UScalar.eq_of_val_eq (by rw [v2]; exact rd.trans (by rw [n]; rfl))
    have b3 : Base X role p false { s with ch := c2 } ((passed H1).sending y ∅ false false .other) :=
      ⟨b2.t, v2 ▸ cs.fields _ _, b2.task, b2.plain, b2.next, b2.who, b2.keys, b2.own, b2.long⟩
    have sent : bytes v.val = sentAt X role ((passed H1).sending y ∅ false false .other) y := by
      rcases b1.who with rfl | ⟨rfl, -⟩
      · have := m4 rfl
        rw [v1, if_neg (by simp), sentAt, Here.messageAt, f, List.filter_cons_of_pos (by exact decide_eq_true b1.ch.member)]
        simp only [List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Here.tagsAt, Here.entryAt, ← hy]
        refine Eq.trans ?_ (if_neg b1.new_ne).symm
        show (if H1.l.party ∈ H1.l.task.parties then _ else _) = if H1.l.party ∈ H1.l.task.parties then _ else _
        split_ifs at this ⊢ <;> exact this
      · exact v1
    simp only [uncurry_apply_pair]
    rw [show (if old = true then ok (c2, decide (c2.round = 4#usize)) else ok (c2, false) : Result _) = ok (c2, old) by cases old <;> simp [r4]]
    simp only [uncurry_apply_pair, bind_tc_ok, if_pos r4, show s.task.sealed = false from b1.task.unsealed, Bool.false_eq_true, if_false]
    refine spec_bind (forget_spec b3) fun s1 ⟨⟨ky, e1⟩, e2⟩ => ?_
    have last : ((passed H1).sending y ∅ false false .other).IsLast ↔ H1.l.party ∈ H1.l.task.parties := by
      unfold Here.IsLast; rw [f]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [if_neg (by simpa using b3.long), if_neg b3.new_ne]; exact decide_eq_true_iff
    show spec _ fun r => kept H.l.task = kept H1.l.task ∧ _
    by_cases u : H1.l.party ∈ H1.l.task.parties
    · rw [if_pos (by simp [eold, mem_olds, u, b1.live_of_old u])]
      simp only [close_eq, deal_none, bind_tc_ok, spec_ok]
      refine ⟨by rw [kt], rfl, plain_other, v, hy ▸ sent, ?_⟩
      exact Eq.mpr (@if_pos _ (_) (hy ▸ last.2 u) _ _ _) ⟨rfl, rfl, b1.live_of_old u⟩
    · rw [if_neg (by simp [eold, mem_olds, u])]
      have i := b1.side.resolve_left u
      refine (spec_ok _).2 ⟨by rw [kt], rfl, plain_other, v, hy ▸ sent, Eq.mpr (@if_neg _ (_) (hy ▸ mt last.1 u) _ _ _) ⟨rfl, ?_⟩⟩
      subst hy
      exact .sum (e2 i) n3 i ⟨rfl, rfl⟩ (by rw [e1, v2]; exact m3) (by rw [e1]; exact b u)
  | @sum keep b n i q f m =>
    simp only [rd, n]
    have b1 := B (by omega)
    rw [if_neg (by omega), n] at b1
    obtain ⟨D, pv, hx⟩ := (if_pos n).mp hd
    rw [← kt, ← ks] at i ⊢
    refine spec_bind (tested_ok b1 m D (A := partyList H.l.task) (by rw [fs, n]; rfl) hx (H.linkAt X x common) { pk := fun _ => [] } (H.auditAt X x) common i (show H1.l.n = 4 by omega))
      fun ⟨ms, s2⟩ ⟨tt, e, L, T⟩ => ?_
    dsimp only at e L T
    have b2 : Base X role p false s2 (forgot H1) := by rw [e]; exact b1.congr b1.ch rfl rfl rfl
    refine spec_mono (finish_send (b2.list rfl L) fun r u => by have := u.2.base.round; simp only [Here.sending, Here.staged, forgot] at this; omega) ?_
    rintro _ ⟨v, c', rfl, v1, v2⟩
    show WentLate X role p H1 keep (afterSum _ _ _ _ _ _) _
    rw [afterSum, if_pos i, tested, Tags.tagTest_eq]
    refine ⟨rfl, nofun, v, v1.trans (sent_erased b2 i (by omega) _ _ _ _ nofun), Eq.mpr (@if_neg _ (_) L.2.2.2.1 _ _ _) ⟨rfl, ?_⟩⟩
    exact .test (k := 1) v2 (show H1.l.n = _ by omega) (by omega) i (by show H1.l.task.testers ⊆ H1.l.task.receivers; exact (if_neg b2.new_ne).le) (by rw [e]) T
  | test w n hk i ec e T =>
    have b1 := B (by omega)
    rw [if_neg (by omega), decide_eq_false (by omega)] at b1
    obtain ⟨j, ej⟩ : ∃ j, c.round.val = j + 6 := ⟨c.round.val - 6, by omega⟩
    rw [ej]
    show spec (Reshare.testing (X := X.ext) _ d) (WentLate X role p H1 _ (afterList p _ _ _ _ _ _ _))
    rw [ls, ← hH]
    exact went_test hG w n hk i e T (hH ▸ b1) cl (G1 (by omega))
  | stored w n i ec e =>
    simp only [rd, n]
    show spec (Reshare.testing (X := X.ext) _ d) _
    unfold Reshare.testing
    simp only [e, core.option.Option.take, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, cl⟩
end Refine.Helped.Reshare
