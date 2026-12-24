import Refine.MoulinMajority.Proof.Reshare.Last
open Common MoulinMajority MoulinMajority.ResharingField
/-! # One round of resharing, for a party and for the coordinator's follower -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Moulin.Reshare
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (X : Tables) (role : Role) (p : Fixed G)

/-- Where the steps stand: before the commit point, after it, or after the store. -/
inductive Pos (G : Setup) | early (k : EarlyRest G) (lock : Bool) | late (keep : OutputShares) (k : LateRest G) | stored (keep : OutputShares)
/-- The code waits in the state H, and the steps go on as the position says. -/
inductive At (s : reshare.Reshare) (H : Here G) : Pos G → Prop
  | greet (w : Waiting' X role p false s H) (n : H.l.n = 0) (g : role = .live → GreetingIs s.greeting p.kem H) (a : Shares p s H) (b : Bare s.coins) :
      At s H (.early (afterGreet H.l.task H.l.party) false)
  | deal (w : Waiting' X role p true s H) (n : H.l.n = 1) (o : Owns role s H) (a : Shares p s H) (b : Bare s.coins) : At s H (.early (afterDeal H.l.task) false)
  | lock (w : Waiting' X role p false s H) (n : H.l.n = 2) (o : Owns role s H) (a : HeldIs role s H (keepAt H p.share)) (b : CoinIs s H (keepAt H p.share)) :
      At s H (.early (afterLock H.l.task) true)
  | sum {keep} (w : Waiting' X role p false s H) (n : H.l.n = 3) (a : HeldIs role s H keep) (b : CoinIs s H keep)
      (e : keep .checkCoin = cut (16, 32) (keep .checkCoin)) : At s H (.late keep (afterSum H.l.task H.l.party p.key p.ρ))
  | coin {keep d} (w : Waiting' X role p false s H) (n : H.l.n = 4) (a : HeldIs role s H keep) (b : HoldsBoth s.sums (2960, 1312) d) :
      At s H (.late keep (afterCoin H.l.task H.l.party p.key p.ρ d))
  | rows {keep d c} (w : Waiting' X role p false s H) (n : H.l.n = 5) (i : H.l.party ∈ H.l.task.receivers) (a : HeldIs role s H keep)
      (b : HoldsBoth s.sums (2960, 1312) d) (e : HoldsBoth s.coins (16, 32) c) : At s H (.late keep (afterRows H.l.task H.l.party p.key p.ρ d (ResharingField.wide c)))
  | stored {keep} (w : Waiting' X role p false s H) (n : H.l.n = 6) : At s H (.stored keep)
abbrev Out := core.result.Result (moulin_majority.Step (Option committee.Share)) Abort × reshare.Reshare
/-- What a round gives where the steps past the commit point go on as f in the state H. -/
def WentLate (H : Here G) (keep : OutputShares) (f : PostCommit G Unit) (r : Out) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H.why) ∧ Closed r.2.ch
  | .send y k => let H' := H.sending (y.body keep) y.echo y.lists y.spread y.step
      y.step = .other ∧ ∃ v, bytes v.val = sentAt X role H' (y.body keep) ∧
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
    | .done κ => κ = kept H.l.task ∧ WentLate X role p (passed H) (keepAt H p.share) (.send (summing H.l.task H.l.party) (afterSum H.l.task H.l.party p.key p.ρ)) r
    | _ => False
  | .late keep k => WentLate X role p H keep (k c lst) r
  | .stored _ => r.1 = .Err .OutOfTurn ∧ Closed r.2.ch
/-- The part of step that follows the tests of the reply. -/
def dispatch [moulin_majority.Ext] (s : reshare.Reshare) (d : wire.Landed) : Result Out :=
  let sent (m : Result (_ × reshare.Reshare)) : Result Out := do
    let (message, s2) ← m
    let (v, c) ← channel.Channel.send s2.ch message
    ok (.Ok (.Send v), { s2 with ch := c })
  match s.ch.round.val with
  | 2 => do
    let (r1, s2) ← reshare.Reshare.deal s d
    match r1 with
    | .Ok m => sent (ok (m, s2))
    | .Err e => ok (.Err e, s2)
  | 3 => sent (reshare.Reshare.dealt s d) | 4 => sent (reshare.Reshare.sum s) | 5 => sent (reshare.Reshare.coin s d)
  | 6 => reshare.Reshare.rows s d | 7 => reshare.Reshare.store s d | _ => ok (.Err .OutOfTurn, s)
theorem step_eq [moulin_majority.Ext] (s : reshare.Reshare) (y : Slice U8) : reshare.Reshare.step s y = (do
    let r ← reshare.Reshare.land s y
    match r.1 with | .Ok d => dispatch r.2 d | .Err e => ok (.Err e, r.2)) := by
  unfold reshare.Reshare.step
  refine congrArg _ (funext fun ⟨r, s1⟩ => ?_)
  cases r with
  | Err e => simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq]
  | Ok d =>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, dispatch]
    generalize s1.ch.round.val = n
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;> try rfl
    refine congrArg (fun f => reshare.Reshare.deal s1 d >>= f) (funext fun ⟨r, s2⟩ => ?_)
    cases r <;> simp only [uncurry_apply_pair, bind_tc_ok, residual_eq]
/-- With its last message an old party erases the pair keys of the run. -/
def leave (r : Out) : Out := match r.1 with
  | .Ok (.Done none _) => (r.1, { r.2 with ch := { r.2.ch with pair_keys := alloc.vec.Vec.new U8 } })
  | _ => r
theorem round_of_step {E : moulin_majority.Ext} {s : reshare.Reshare} {y : Slice U8} {P : Out → Prop}
    (h : reshare.Reshare.step (X := E) s y ⦃ r => P (leave r) ⦄) : reshare.Reshare.round (X := E) s y ⦃ r => P r ⦄ := by
  unfold reshare.Reshare.round
  refine spec_bind h fun ⟨r, s1⟩ hr => ?_
  rcases r with (m | ⟨_ | x, m⟩) | a <;> simp only [uncurry_apply_pair, reshare.leaves, empty_eq, bind_tc_ok, Bool.false_eq_true, if_false, if_true] <;>
    exact (spec_ok _).2 hr

variable {X role p} {s : reshare.Reshare} {H : Here G}
theorem WentLate.leave {keep f} {r : Out} (h : WentLate X role p H keep f r) : WentLate X role p H keep f (leave r) := by
  obtain ⟨r, s⟩ := r
  rcases r with (m | ⟨_ | x, m⟩) | a <;> try exact h
  cases f with
  | send y k =>
    obtain ⟨a, v, b, c⟩ := h
    refine ⟨a, v, b, ?_⟩
    split_ifs at c ⊢
    · exact c
    · cases c.1
  | ask z k =>
    cases z with
    | store key share => obtain ⟨-, -, -, v, y, c, -⟩ := h; cases c
    | _ => exact h.elim
  | fail => cases h.1
  | done => exact h.elim
theorem Went.leave {c lst y} {r : Out} (h : Went X role p H c lst r y) : Went X role p H c lst (leave r) y := by
  cases y with
  | late keep k => exact WentLate.leave h
  | stored => obtain ⟨r, s⟩ := r; obtain rfl : r = _ := h.1; exact h
  | early k lock =>
    dsimp only [Went] at h ⊢
    generalize k c lst = f at h ⊢
    cases f with
    | send z k' => obtain ⟨r, s⟩ := r; obtain ⟨a, v, b, e⟩ := h; obtain rfl : r = _ := b; exact ⟨a, v, rfl, e⟩
    | done κ => exact ⟨h.1, h.2.leave⟩
    | _ => exact h.elim
theorem At.waiting {x} (h : At X role p s H x) : Waiting' X role p (decide (H.l.n = 1)) s H ∧ H.l.n < 7 := by
  cases h with
  | greet w n | deal w n | lock w n | sum w n | coin w n | rows w n | stored w n => rw [n]; exact ⟨w, by omega⟩
theorem not_last {early} (h : Base X role p early s H) {b e l st} (hs : st = .other ∨ st = .commit)
    (hf : ∀ w by' to' F m, Field.echo w by' to' F m ∈ H.l.fields → H.l.party ∈ to') : ¬ (H.sending b e l false st).IsLast := by
  have f : (H.sending b e l false st).l.fields = H.l.fields := by rcases hs with rfl | rfl <;> rfl
  unfold Here.IsLast
  rw [f, List.any_eq_true]
  rintro ⟨g, hg, u⟩
  cases g <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at u
  · exact u.1 (hf _ _ _ _ _ hg)
  · exact u h.plain.2
theorem went (hG : Laid G) {y} (h : At X role p s H y) {o : Host} (ho : role = .live → o.seed = p.kem) {x : Cut G} {common : Bytes} {c : channel.Channel}
    (hc : ChannelIs role (decide (H.l.n = 1)) 0 c { H with l := H.linkAt X x common }) (cl : Closed c) {d : wire.Landed} (hd : LandedIs role H.l d x common) :
    @dispatch X.ext { s with ch := c } d ⦃ r =>
      Went X role p (H.afterAt X o x common) (H.landingAt X x common).r (H.landingAt X x common).lst r y ⦄ := by
  have W := h.waiting.1
  have k := took_afterAt X H o x common
  have rd : c.round.val = H.l.n + 2 := by have := hc.round; rw [show (H.linkAt X x common).start = 0 from W.base.plain.1] at this; exact this
  have ls : (H.landingAt X x common).lst = (H.landingAt X x common).r.list := if_neg (by simp [W.spread])
  have fs := fields_eq W.base.t W.base.plain.2
  have own (h0 : H.l.n ≠ 0) (h1 : H.l.n ≠ 1) : (H.afterAt X o x common).own = H.own := by
    unfold Here.own; rw [(k.kept h0).1, k.dith h1, k.handed, Task.receives, if_pos W.base.k, if_neg h1]
  have kp (h0 : H.l.n ≠ 0) (h1 : H.l.n ≠ 1) : keepAt (H.afterAt X o x common) p.share = keepAt H p.share := by
    unfold keepAt; rw [own h0 h1, k.t, k.party]
  have kt := k.t; have ks := k.party; have kn := k.n; have kh := k.handed; have kq := k.past
  have kk := fun a => (k.kept a).1
  have B (hn : H.l.n ≠ 0) := W.base.after hn hc o
  generalize hH : H.afterAt X o x common = H1 at *
  have quiet {e} {s'} (b : Base X role p e s' H1) (y ec li st) (hs : st = Step.other ∨ st = .commit) (n : H1.l.n ≠ 0) :
      role ≠ .follower → (H1.sending y ec li false st).Sized X := fun _ => sized_of_values fun f hf => by
    rw [show (H1.sending y ec li false st).l.fields = H1.l.fields by rcases hs with rfl | rfl <;> rfl, fields_eq b.t b.plain.2] at hf
    have := h.waiting.2
    generalize H1.l.n = m at *
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    all_goals simp at hf
    all_goals first | (rcases hf with rfl | rfl <;> simp) | (subst hf; simp)
  unfold dispatch
  cases h with
  | greet w n g a b =>
    simp only [rd, n]
    refine spec_bind (deal_ok w.base n (o := o) (fun lv => ho lv ▸ g lv) (by simpa [n] using hc) hd) fun ⟨r, s2⟩ ⟨m, r1, r2, r3, r4, r5, r6⟩ => ?_
    dsimp only at r1 r2 r3 r4 r5 r6
    rw [hH] at r2 r3 r4
    rw [← kt, ← ks] at r3 ⊢
    subst r1
    have f : H1.l.fields = [.deal false, .deal true] := by rw [fields_eq r2.t r2.plain.2, kn, n]; rfl
    simp only [uncurry_apply_pair, bind_tc_ok]
    refine spec_bind (r2.send (.inl rfl) (by omega) (by simp [f, isTagged]) (quiet r2 _ _ _ _ (.inl rfl) (by omega)) (back_of_quiet X rfl) r3)
      fun ⟨v, c'⟩ ⟨v1, v2⟩ => (spec_ok _).2 ⟨not_last r2 (.inl rfl) (by simp [f]), v, rfl, v1, ?_⟩
    exact .deal v2 (kn.trans (by rw [n])) r4 (fun u => r5 ▸ a (by rw [← kt, ← ks]; exact u)) (r6 ▸ b)
  | deal w n ow a b =>
    simp only [rd, n]
    have b1 := B (by omega)
    rw [n] at b1
    obtain ⟨a1, a2, e, o1, o2⟩ := ow
    refine spec_bind (dealt_ok b1 (by omega) ⟨a1, a2, e, o1.congr kt ks (kk (by omega)), o2.congr kt ks (kk (by omega))⟩
      (fun u => a (by rw [← kt, ← ks]; exact u)) b hd kt.symm ks.symm (by rw [fs, n]; rfl)
      (by rw [kh, Task.receives, if_pos w.base.k, if_pos n]; rfl)) fun ⟨m, s2⟩ ⟨r1, r2, r3, r4, r5⟩ => ?_
    dsimp only at r1 r2 r3 r4 r5
    have f : H1.l.fields = [.echo "dealt" (partyList H1.l.task) (partyList H1.l.task)] := by rw [fields_eq r1.t r1.plain.2, kn, n]; rfl
    simp only [uncurry_apply_pair]
    refine spec_bind (r1.send (.inr rfl) (by omega) (fun g hg _ => by
        rw [f, List.mem_singleton] at hg; subst hg; exact ⟨by omega, fun j hj => mem_union.2 (mem_partiesOf.1 hj)⟩)
      (quiet r1 _ _ _ _ (.inr rfl) (by omega)) (back_of_quiet X rfl) r2) fun ⟨v, c'⟩ ⟨v1, v2⟩ => (spec_ok _).2 ?_
    rw [← kt]
    exact ⟨not_last r1 (.inr rfl) (by simp only [f, List.mem_singleton]; rintro _ _ _ _ _ ⟨⟩; exact r1.ch.member), v, rfl, v1,
      .lock v2 (kn.trans (by rw [n])) ⟨a1, a2, r5 ▸ e, o1.congr kt ks (kk (by omega)), o2.congr kt ks (kk (by omega))⟩ r3 r4⟩
  | lock w n ow a b =>
    simp only [rd, n]
    have b1 := B (by omega)
    rw [n] at b1
    obtain ⟨a1, a2, e, o1, o2⟩ := ow
    rw [← kp (by omega) (by omega)] at a b
    unfold HeldIs at a; unfold CoinIs at b
    rw [← kt, ← ks] at a b
    refine spec_bind (sum_ok b1 (by omega) ⟨a1, a2, e, o1.congr kt ks (kk (by omega)), o2.congr kt ks (kk (by omega))⟩ a) fun ⟨m, s2⟩ ⟨r1, r2⟩ => ?_
    dsimp only at r1 r2
    have b2 : Base X role p false s2 (passed H1) := by rw [r2]; exact b1.passed.congr b1.passed.ch rfl rfl rfl
    have f : (passed H1).l.fields = [.sum H1.l.task.partyList [(false, 2960), (true, 1312)]] := by show H1.l.fields = _; rw [fields_eq b1.t b1.plain.2, kn, n]; rfl
    simp only [uncurry_apply_pair]
    refine spec_bind (b2.send (.inl rfl) (by show H1.l.n < 7; omega) (by simp [f, isTagged])
      (fun _ => sized_of_values fun g hg => by rw [List.mem_singleton.1 (f ▸ hg : g ∈ [_])]; simp) (back_of_quiet X rfl) r1)
      fun ⟨v, c'⟩ ⟨v1, v2⟩ => (spec_ok _).2 ⟨by rw [kt], rfl, v, v1, ?_⟩
    refine Eq.mpr (@if_neg _ (_) (not_last b2 (.inl rfl) (by simp [f])) _ _ _) ?_
    refine ⟨rfl, .sum v2 (kn.trans (by rw [n])) (by rw [r2]; exact a) (by rw [r2]; exact b) (funext fun k => twin_ext fun g => ?_)⟩
    by_cases u : H1.l.party ∈ H1.l.task.parties <;> simp [keepAt, kept, u, half_cut]
    omega
  | @sum keep w n a b e =>
    simp only [rd, n]
    have b1 := B (by omega)
    rw [n] at b1
    unfold HeldIs at a; unfold CoinIs at b
    rw [← kt, ← ks] at a b ⊢
    refine spec_bind (coin_ok b1 (by omega) b hd (by rw [fs, n]; rfl) (H.linkAt X x common) { pk := fun _ => [] } (H.auditAt X x) common) fun ⟨m, s2⟩ ⟨r1, r2, r3⟩ => ?_
    dsimp only at r1 r2 r3
    have b2 : Base X role p false s2 H1 := by rw [r2]; exact b1.congr b1.ch rfl rfl rfl
    have f : H1.l.fields = [.echo "coin" H1.l.task.partyList (partyList H1.l.task) [(false, 16), (true, 32)]] := by rw [fields_eq b1.t b1.plain.2, kn, n]; rfl
    simp only [uncurry_apply_pair]
    refine spec_bind (b2.send (.inl rfl) (by omega) (fun g hg _ => by
        rw [f, List.mem_singleton] at hg; subst hg; exact ⟨by omega, fun j hj => mem_olds.1 hj⟩) (quiet b2 _ _ _ _ (.inl rfl) (by omega)) ?_ r1)
      fun ⟨v, c'⟩ ⟨v1, v2⟩ => (spec_ok _).2 ⟨rfl, v, v1, ?_⟩
    · by_cases u : H1.l.party ∈ H1.l.task.parties
      · refine back_of_cut X (roundOk_session b2.sound b2.plain.2) rfl (f := .echo "coin" H1.l.task.partyList (partyList H1.l.task) [(false, 16), (true, 32)])
          (f ▸ List.mem_singleton_self _ : _ ∈ H1.l.fields) rfl (by simp) (mem_olds.2 u) ?_
        rw [echo_entry]
        show ite _ _ _ = cut (16, 32) (ite _ _ _)
        rw [if_pos u]; exact e
      · exact back_of_quiet X (by simp [Here.sending, coining, u])
    · refine Eq.mpr (@if_neg _ (_) (not_last b2 (.inl rfl) (by simp only [f, List.mem_singleton]; rintro _ _ _ _ _ ⟨⟩; exact b2.ch.member)) _ _ _) ?_
      exact ⟨rfl, .coin v2 (kn.trans (by rw [n])) (by rw [r2]; exact a) r3⟩
  | @coin keep ds w n a b =>
    simp only [rd, n]
    have b1 := B (by omega)
    rw [n] at b1
    unfold HeldIs at a
    rw [← kt, ← ks] at a ⊢
    have f : H1.l.fields = [.echo "rows" (partyList H1.l.task) H1.l.task.receiverList [(false, 16), (true, 32)]] := by rw [fields_eq b1.t b1.plain.2, kn, n]; rfl
    refine spec_mono (rows_ok b1 (by omega) cl a hd kt.symm (l' := H.linkAt X x common) rfl (by rw [fs, n]; rfl) { pk := fun _ => [] } (H.auditAt X x) common) fun r hr => ?_
    show WentLate X role p H1 keep (afterCoin _ _ _ _ _ _ _) r
    rw [ls, afterCoin]
    split at hr
    · rename_i e
      rw [show fit _ _ _ (H.landingAt X x common).r.list = none from e]
      refine ⟨hr.1.trans ?_, hr.2⟩
      unfold Here.why; simp only [b1.plain.2, b1.t, kn, n]; rfl
    · rename_i z e
      rw [show fit _ _ _ (H.landingAt X x common).r.list = some z from e]
      obtain ⟨v, v1, v2⟩ := hr
      refine ⟨rfl, v, v1, ?_⟩
      by_cases u : H1.l.party ∈ H1.l.task.parties
      · rw [if_pos u] at v2
        refine Eq.mpr (@if_pos _ (_) ?_ _ _ _) ⟨v2.1, v2.2, b1.live_of_old u⟩
        show (H1.l.fields.any fun | .echo w _ to' .. => H1.l.party ∉ to' ∧ (H1.l.task.slots = 0 ∨ w = "locked") | .toCoordinator .. => H1.l.attempts ≠ 0 | _ => false) = true
        rw [f]
        simpa [mem_news, b1.k] using b1.apart u
      · rw [if_neg u] at v2
        have nw := b1.side.resolve_left u
        refine Eq.mpr (@if_neg _ (_) (not_last b1 (.inl rfl) (by simp only [f, List.mem_singleton]; rintro _ _ _ _ _ ⟨⟩; exact mem_news.2 nw)) _ _ _) ?_
        exact ⟨v2.1, .rows v2.2.1 (kn.trans (by rw [n])) nw (by unfold HeldIs; rw [v2.2.2.1]; exact a) (v2.2.2.2.1 ▸ b) v2.2.2.2.2⟩
  | @rows keep ds cs w n i a b e =>
    simp only [rd, n]
    have b1 := B (by omega)
    rw [n] at b1
    unfold HeldIs at a
    rw [← kt, ← ks] at a i ⊢
    have f : H1.l.fields = [.echo "stored" H1.l.task.receiverList H1.l.task.receiverList] := by rw [fields_eq b1.t b1.plain.2, kn, n]; rfl
    refine spec_mono (store_ok hG b1 (by omega) cl i a b e hd kt.symm (l' := H.linkAt X x common) rfl (by rw [fs, n]; rfl) { pk := fun _ => [] } (H.auditAt X x) common) fun r hr => ?_
    show WentLate X role p H1 keep (afterRows _ _ _ _ _ _ _ _) r
    rw [ls, afterRows]
    dsimp only at hr
    by_cases u : Passes H1.l.task p.ρ ds (ResharingField.wide cs) (H.landingAt X x common).r.list
    · rw [if_pos ⟨i, u⟩]
      obtain ⟨v, y, v1, v2, v3, v4, v5⟩ := (if_pos u ▸ hr :)
      exact ⟨rfl, rfl, not_last b1 (.inl rfl) (by simp only [f, List.mem_singleton]; rintro _ _ _ _ _ ⟨⟩; exact mem_news.2 i), v, y, v1, v2,
        .stored v3 (kn.trans (by rw [n])), v4, v5⟩
    · rw [if_neg fun a => u a.2]
      obtain ⟨v1, v2⟩ := (if_neg u ▸ hr :)
      refine ⟨v1.trans ?_, v2⟩
      unfold Here.why; simp only [b1.plain.2, b1.t, kn, n, kq]
      rw [if_neg (show ¬ (0 ≠ 0) by simp)]
      refine congrArg _ (Eq.trans ?_ (apply_ite faultOf _ .falseRelation .inconsistent).symm)
      congr
  | stored w n =>
    simp only [rd, n]
    exact (spec_ok _).2 ⟨rfl, cl⟩
end Refine.Moulin.Reshare
