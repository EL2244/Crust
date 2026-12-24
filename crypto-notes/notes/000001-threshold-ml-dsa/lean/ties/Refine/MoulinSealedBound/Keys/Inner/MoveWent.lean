import Refine.MoulinSealedBound.Keys.Inner.MoveFinish
open Common MoulinMajority
/-! # The steps of a sealed resharing after the tests of a reply -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Moulin.ShutMove
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Reshare
open Refine.Moulin.Shut (bareCh viewCh rehash shutView)
open Refine.Moulin.ShutKey (host keyAfter greeting)
variable {G : Setup} {X : Tables} {role : Role} {p : Fixed G} {s : reshare.Reshare} {H : Here G}
/-- Round 2, on the sealed task and a channel whose hash is v. -/
theorem deal_shut {t q} (h : Base X .live p false (bare t s) (reparts H q)) (h0 : H.l.n = 0) {o : Host} (hg : GreetingIs s.greeting o.seed H)
    (ht : s.task.group = t.group ∧ owned s.task.parts.val = H.l.parts) {x : Cut G} {common v : Bytes} {c : channel.Channel}
    (hc : ChannelIs .live false 0 (bareCh c) (rehash { H with l := H.linkAt X x common } v)) {d : wire.Landed} (hd : LandedIs .live H.l d x common) :
    reshare.Reshare.deal (X := X.ext) { s with ch := bareCh c } d ⦃ r =>
      let H1 := reparts (rehash (H.afterAt X o x common) v) q; let y := dealing H.l.task H.l.party
      ∃ m, r.1 = .Ok m ∧ Base X .live p true { r.2 with task := t } H1 ∧ MessageIs X .live (H1.sent' y) (y.body H1.own) m ∧ Owns .live r.2 H1 ∧
        r.2.held = s.held ∧ r.2.coins = s.coins ⦄ := by
  have k := took_afterAt X H o x common
  obtain ⟨pv, hx, -⟩ := hd.cut
  unfold reshare.Reshare.deal
  simp only [core.mem.take, pairs.Greeting.Insts.CoreDefaultDefault.default, secret_new, empty_eq,
    bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (finish_shut X (H := H) (context_nine X (ht.1 ▸ h.task.group) h.new_ne ht.2) h.attempts h0 h.plain.2 hg
    (fun j hj ne u e => by have := h.keys rfl j hj ne (.inr u); rw [show (reparts H q).keys j = [] from e] at this; cases this) hc hd) fun ⟨r, c1⟩ ⟨r1, r2⟩ => ?_
  dsimp only at r1 r2
  subst r1
  have e : (H.afterAt X o x common).l.start = H.l.start ∧ (H.afterAt X o x common).l.attempts = H.l.attempts := by rw [k.link]; exact ⟨rfl, rfl⟩
  have kf (j) := keys_first X (H := H) h.sound h.ch.member h0 h.plain.2 hx o j
  have nm : (reparts (rehash (H.afterAt X o x common) v) q).Named X := named_first (X := X) (H := H) (x := x) (common := common) h.sound h0 o
  replace r2 : ChannelIs .live true 0 c1 (reparts (rehash (H.afterAt X o x common) v) q) := r2.congr rfl rfl rfl rfl rfl rfl rfl fun _ => rfl
  have kt : (reparts (rehash (H.afterAt X o x common) v) q).l.task = H.l.task := k.t
  have ks : (reparts (rehash (H.afterAt X o x common) v) q).l.party = H.l.party := k.party
  have kn : (reparts (rehash (H.afterAt X o x common) v) q).l.n = H.l.n + 1 := k.n
  have pl : (reparts (rehash (H.afterAt X o x common) v) q).l.start = 0 ∧ (reparts (rehash (H.afterAt X o x common) v) q).l.attempts = 0 :=
    ⟨e.1.trans h.plain.1, e.2.trans h.plain.2⟩
  have pq : (reparts (rehash (H.afterAt X o x common) v) q).l.parts = q := rfl
  rw [show (H.afterAt X o x common).keys = (reparts (rehash (H.afterAt X o x common) v) q).keys from rfl] at kf
  clear k e
  generalize reparts (rehash (H.afterAt X o x common) v) q = H1 at *
  have B (g own) : Base X .live p true { s with ch := c1, task := t, greeting := g, own := own } H1 := by
    refine ⟨kt.trans h.t, r2, by rw [kt, pq]; exact h.task, pl, h.next, .inl rfl, fun _ _ => nm, fun a j hj ne _ => ?_, fun a b => ?_⟩
    · rw [kt] at hj; rw [ks] at ne
      have := kf j
      split_ifs at this with u
      exacts [this, this ▸ h.keys a j hj ne (.inr u)]
    · rw [kt, ks] at b
      have := kf H.l.party
      rw [if_neg (by
        have n : H.l.party ∉ H.l.task.parties := fun u => h.apart u b
        have nd : (partyList H.l.task).Nodup := h.sound.nodup
        rw [show H.l.task = p.t from h.t] at n nd ⊢
        simp only [greeted, if_neg n]; exact nd.not_mem_erase)] at this
      rw [ks, this]; exact h.own a b
  have b := B s.greeting s.own
  have n1 : H1.l.n = 1 := by rw [kn, h0]
  have N : Role.live ≠ .follower → H1.Named X := fun _ => nm
  simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, deals_eq, deal0, deal1]
  refine spec_bind (deal_send_spec r2 (fun _ => rfl) N (b.deal false (d := plainDeal) rfl rfl)) fun ⟨a1, e1⟩ ⟨o1, m1⟩ => ?_
  refine spec_bind (deal_send_spec r2 (fun _ => rfl) N (b.deal true (d := keptDeal) rfl rfl)) fun ⟨a2, e2⟩ ⟨o2, m2⟩ => ?_
  simp only [uncurry_apply_pair]
  rw [← kt, ← ks]
  refine spec_bind (deal_field_spec (b.deal false (d := plainDeal) rfl rfl) (l := (H1.sent' (dealing H1.l.task H1.l.party)).l) rfl r2.group) fun f1 g1 => ?_
  refine spec_bind (single_spec f1 e1) fun ⟨fs, es⟩ ⟨u1, u2⟩ => ?_
  simp only [uncurry_apply_pair]
  refine spec_bind (deal_field_spec (b.deal true (d := keptDeal) rfl rfl) (l := (H1.sent' (dealing H1.l.task H1.l.party)).l) rfl r2.group) fun f2 g2 => ?_
  dsimp only at u1 u2
  step as ⟨fs', v1⟩
  step as ⟨es', v2⟩
  have f : (H1.sent' (dealing H1.l.task H1.l.party)).l.fields = [.deal false, .deal true] := by
    show H1.l.fields = _; rw [fields_eq b.t b.plain.2, n1]; rfl
  refine ⟨_, rfl, B _ _, ⟨?_, ?_⟩, a1, a2, by simp, o1, o2⟩
  · rw [FieldsAre, f, v1, u1]; exact .cons g1 (.cons g2 .nil)
  · rw [f, v2, u2]; exact .cons (m1 _ _ rfl rfl rfl) (.cons (m2 _ _ rfl rfl rfl) .nil)

/-- The later rounds, on a channel whose hash is v. -/
theorem went_shut (hG : Laid G) {y} (h : At X role p s H y) (n0 : H.l.n ≠ 0) (o : Host) {x : Cut G} {common v : Bytes} {c : channel.Channel}
    (hc : ChannelIs role (decide (H.l.n = 1)) 0 c (rehash (H.afterAt X o x common) v)) (cl : Closed c) {d : wire.Landed} (hd : LandedIs role H.l d x common) :
    @dispatch X.ext { s with ch := c } d ⦃ r =>
      Went X role p (rehash (H.afterAt X o x common) v) (H.landingAt X x common).r (H.landingAt X x common).lst r y ⦄ := by
  have W := h.waiting.1
  have k := took_afterAt X H o x common
  have e : (H.afterAt X o x common).l.parts = H.l.parts ∧ (H.afterAt X o x common).l.start = H.l.start ∧
    (H.afterAt X o x common).l.attempts = H.l.attempts := by rw [k.link]; exact ⟨rfl, rfl, rfl⟩
  have rd : c.round.val = H.l.n + 2 := by
    have : c.round.val + (H.afterAt X o x common).l.start = (H.afterAt X o x common).l.n + 1 + 0 := hc.round
    rw [e.2.1, W.base.plain.1, k.n] at this; exact this
  have ls : (H.landingAt X x common).lst = (H.landingAt X x common).r.list := if_neg (by simp [W.spread])
  have fs := fields_eq W.base.t W.base.plain.2
  have own (h0 : H.l.n ≠ 0) (h1 : H.l.n ≠ 1) : (rehash (H.afterAt X o x common) v).own = H.own := by
    show (H.afterAt X o x common).own = _
    unfold Here.own; rw [(k.kept h0).1, k.dith h1, k.handed, Task.receives, if_pos W.base.k, if_neg h1]
  have kp (h0 : H.l.n ≠ 0) (h1 : H.l.n ≠ 1) : Reshare.keepAt (rehash (H.afterAt X o x common) v) p.share = Reshare.keepAt H p.share := by
    unfold Reshare.keepAt; rw [own h0 h1, show (rehash (H.afterAt X o x common) v).l.task = _ from k.t, show (rehash (H.afterAt X o x common) v).l.party = _ from k.party]
  have kt : (rehash (H.afterAt X o x common) v).l.task = _ := k.t
  have ks : (rehash (H.afterAt X o x common) v).l.party = _ := k.party
  have kn : (rehash (H.afterAt X o x common) v).l.n = _ := k.n
  have kh : (rehash (H.afterAt X o x common) v).handed = _ := k.handed
  have kq : (rehash (H.afterAt X o x common) v).past = _ := k.past
  have kk : H.l.n ≠ 0 → (rehash (H.afterAt X o x common) v).named = _ := fun a => (k.kept a).1
  have ky : (rehash (H.afterAt X o x common) v).keys = _ := (k.kept n0).2.1
  have B (hn : H.l.n ≠ 0) : Base X role p (decide (H.l.n = 1)) { s with ch := c } (rehash (H.afterAt X o x common) v) :=
    ⟨kt.trans W.base.t, hc, by rw [kt, show (rehash (H.afterAt X o x common) v).l.parts = _ from e.1]; exact W.base.task,
      ⟨e.2.1.trans W.base.plain.1, e.2.2.trans W.base.plain.2⟩, W.base.next, by rw [kt, ks]; exact W.base.who, fun a _ => (W.base.named a hn).afterAt hn o,
      fun a j hj ne _ => by rw [kt] at hj; rw [ks] at ne; rw [ky]; exact W.base.keys a j hj ne (.inl hn),
      fun a b => by rw [kt, ks] at b; rw [ky, ks]; exact W.base.own a b⟩
  clear k e own ky
  generalize rehash (H.afterAt X o x common) v = H1 at *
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
  | greet w n g a b => exact absurd n n0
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
    have b2 : Base X role p false s2 (Reshare.passed H1) := by rw [r2]; exact b1.passed.congr b1.passed.ch rfl rfl rfl
    have f : (Reshare.passed H1).l.fields = [.sum H1.l.task.partyList [(false, 2960), (true, 1312)]] := by show H1.l.fields = _; rw [fields_eq b1.t b1.plain.2, kn, n]; rfl
    simp only [uncurry_apply_pair]
    refine spec_bind (b2.send (.inl rfl) (by show H1.l.n < 7; omega) (by simp [f, isTagged])
      (fun _ => sized_of_values fun g hg => by rw [List.mem_singleton.1 (f ▸ hg : g ∈ [_])]; simp) (back_of_quiet X rfl) r1)
      fun ⟨v, c'⟩ ⟨v1, v2⟩ => (spec_ok _).2 ⟨by rw [kt], rfl, v, v1, ?_⟩
    refine Eq.mpr (@if_neg _ (_) (not_last b2 (.inl rfl) (by simp [f])) _ _ _) ?_
    refine ⟨rfl, .sum v2 (kn.trans (by rw [n])) (by rw [r2]; exact a) (by rw [r2]; exact b) (funext fun k => twin_ext fun g => ?_)⟩
    by_cases u : H1.l.party ∈ H1.l.task.parties <;> simp [Reshare.keepAt, kept, u, half_cut]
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
    by_cases u : Reshare.Passes H1.l.task p.ρ ds (ResharingField.wide cs) (H.landingAt X x common).r.list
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
end Refine.Moulin.ShutMove
