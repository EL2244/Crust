import Refine.MoulinHelped.Proof.Engine.CheckStands
import Refine.MoulinHelped.Proof.Engine.CheckTests
import Refine.MoulinHelped.Proof.Engine.Join
open Common Refine.Moulin Moulin MoulinMajority MoulinMajority.Check MoulinHelped
/-! # The steps of the check -/
noncomputable section
namespace Refine.Helped.Check
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Eng Refine.Helped.Pts
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} {X : Tables} {role : Role} {e : engine.Engine} {ch : channel.Channel} {H : Here G} {n : ℕ}
  {l l' : Link G} {d : wire.Landed} {x : Cut G} {common : Bytes} {seen : List OpenedRelation} {r₀ : Kp × Kq} {τ₂ τ₄ : Sums} {r₁ : Kp}
abbrev Message := alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)
/-- A step that gives a message, where the model goes on as f. -/
def Gives (X : Tables) (role : Role) (H : Here G) (j : ℕ) (f : PreCommit G Unit) (r : core.result.Result Message Abort × engine.Engine) : Prop :=
  f = .fail ∧ r.1 = .Err (faultOf H.why) ∨ ∃ s k m, f = .send s k ∧ r.1 = .Ok m ∧ CheckSends X role (At X role) H (j + 1) s k r.2 m
theorem pieces_at (h : Holds role e H.l.task H.l.party H.own) (F : Fits H.l.task) {β : Type} {go : Array Usize 2#usize → Result β} {Q : β → Prop}
    (hgo : ∀ k1 k2 a, a.val = [k1, k2] → k1.val = H.l.task.plan.k1 → k2.val = H.l.task.plan.k2 → go a ⦃ Q ⦄) : (fold.pieces e.sizes.products >>= go) ⦃ Q ⦄ :=
  spec_bind (Eng.pieces_spec _ F.sized _ h.sizes.products) fun a ha => by
    obtain ⟨u, v, e⟩ := List.length_eq_two.1 a.property
    rw [e] at ha; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
    exact hgo u v a e ha.1 ha.2
theorem first_of {T : Type} {a : Array T 2#usize} {u v : T} (h : a.val = [u, v]) : Array.index_usize a 0#usize = ok u := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (Array.index_usize_spec a 0#usize (by simp)); rw [e, hy]; simp [h]
theorem second_of {T : Type} {a : Array T 2#usize} {u v : T} (h : a.val = [u, v]) : Array.index_usize a 1#usize = ok v := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (Array.index_usize_spec a 1#usize (by simp)); rw [e, hy]; simp [h]
theorem one_of {T : Type} {a : Array T 1#usize} {u : T} (h : a.val = [u]) : Array.index_usize a 0#usize = ok u := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (Array.index_usize_spec a 0#usize (by simp)); rw [e, hy]; simp [h]
theorem empty_val {T : Type} : (Array.to_slice (Std.Array.empty T)).val = [] := List.length_eq_zero_iff.1 (by simp)
theorem pair_is {a b : KP} {u v : Kp} (ha : KIs a u) (hb : KIs b v) : KIs ((Array.make 2#usize [a, b]).val[0]'(by simp)) u ∧
    KIs ((Array.make 2#usize [a, b]).val[1]'(by simp)) v := ⟨by simp only [Array.make]; exact ha, by simp only [Array.make]; exact hb⟩
theorem cons_folded (R : Fold) (c : Pairs) (ρ τ r x₀ y₀) {i : ℕ} (hi : i < R.size + 1) :
    (if i = 0 then x₀ else R.ext c.x r (i - 1)) = ((R.folded c ρ τ r).cons x₀ y₀).x i ∧
    (if i = 0 then y₀ else R.ext c.y r (i - 1)) = ((R.folded c ρ τ r).cons x₀ y₀).y i := by
  rcases i with _ | i
  · exact ⟨rfl, rfl⟩
  · exact ⟨(if_pos (show i < R.size by omega)).symm, (if_pos (show i < R.size by omega)).symm⟩
theorem quad_shift (f : ℕ → Fp) (a b c : ℕ) (h : a + b = c) : quadAt (fun k => f (a + k)) b = quadAt f c :=
  quadAt_congr fun k _ => by rw [← h, Nat.add_assoc]
theorem round_val (hc : ChannelIs role true 0 ch H) {j} (h : Stands X role e H j) : ch.round.val = H.l.n + 1 := by
  have := hc.round; rwa [h.within.start] at this
theorem round_lt (hc : ChannelIs role true 0 ch H) {j} (h : Stands X role e H j) : ch.round.val < 32 := by
  have := h.within.few; rw [round_val hc h]; omega
/-- A sum of the check. -/
theorem sends_sum (hc : ChannelIs role true 0 ch H) {j k m} (h : Stands X role e H j) (hj : j < 6) (hn : n + j = H.l.n + 1)
    (hp : Phase role e H.l.task H.l.party H.own n (j + 1) k) {c : ℕ} (hf : (checkRounds H.l.task).getD j [] = [.sum H.l.task.dealers [(false, c)]])
    {y : PartyState G → ℕ → Kp} (hm : ∀ (H' : Here G) (b : MoulinHelped.Message G), H'.l.task = H.l.task → H'.l.party = H.l.party →
      b.sum = H.own.padded H.l.task H.l.party (n + j) c (flatten (y H.own)) → PartIs X role H' b [.sum H.l.task.dealers [(false, c)]] m) :
    CheckSends X role (At X role) H (j + 1) (shows H.l.task H.l.party (n + j) c y) k e m :=
  sends hc h hj hn hp rfl rfl hf (hm _ _ rfl rfl rfl) (by simp [isTagged]) (by simp) fun _ c => by cases c

theorem start_spec (hc : ChannelIs role true 0 ch H) (h : Stands X role e H 0) {a} (he : EngineAt role e H.l.task H.l.party H.own seen a [] 0 [] false)
    (hb : (seen.map (·.1.1.length)).sum ≤ H.l.task.plan.products) : engine.Engine.check_start e ch ⦃ m =>
      ∃ s k, H.l.task.plan.check H.l.task H.l.party seen (H.l.n + 1) = .send s k ∧ CheckSends X role (At X role) H 1 s k e m ⦄ := by
  unfold engine.Engine.check_start
  have F := fits_of hc.group.sound h.small.plain.2
  set z : Vals := narrow (quadAt (own H.l.task.plan H.l.task H.l.party H.own) 0, (wide (H.l.task.plan.points H.l.task H.l.party H.own false)).2)
  refine spec_bind (own_values_spec h.holds 0#usize suite.D (by rw [F.plain, d_val]; simp; omega)) fun s hs => ?_
  rw [d_val] at hs
  refine spec_bind (?_ : _ ⦃ (p : alloc.vec.Vec U8) => p.val.length ≤ 44 ∧ (Deals role H.l.task H.l.party → bytes p.val = MoulinHelped.pack [(false, 8)] z) ⦄) fun p hp => ?_
  · split_ifs at hs with c
    · exact spec_mono (entry_p (z := z) (hs.congr fun k hk => by simp [z, narrow, nth_quadAt _ _ hk]) (by omega)) fun r hr =>
        ⟨(packed_le hr).le, fun _ => hr⟩
    · exact spec_mono (entry_p (n := 0) (z := z) (hs ▸ Fps.nil _) (by omega)) fun r hr => ⟨by rw [packed_le hr]; decide, fun a => absurd a c⟩
  erw [secret_deref, bind_tc_ok]
  refine spec_bind (?_ : _ ⦃ (p : alloc.vec.Vec U8) => p.val.length ≤ 46 ∧ (Deals role H.l.task H.l.party → bytes p.val = MoulinHelped.pack [(true, 16)] z) ⦄) fun q hq => ?_
  · have := h.holds.plain
    split_ifs at this with c
    · rw [F.plain] at this
      refine spec_mono (entry_q (n := 16) (z := z) ?_ (by omega)) fun r hr => ⟨(packed_le hr).le, fun _ => hr⟩
      rw [deref_val]
      exact this.2.trans (List.map_congr_left fun k hk => by simp [z, narrow, wide, nth, List.mem_range.1 hk])
    · exact spec_mono (entry_q (n := 0) (z := z) (by rw [deref_val, this.2]; rfl) (by omega)) fun r hr =>
        ⟨by rw [packed_le hr]; decide, fun a => absurd a c⟩
  erw [secret_deref, bind_tc_ok]
  refine spec_bind (join_bytes p _ (by rw [deref_val]; omega)) fun u hu => ?_
  step as ⟨v2, h2⟩
  step as ⟨v3, h3⟩
  rw [d_val] at h2; rw [dq_val] at h3
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (coin_field_spec (l := H.l) hc.group rfl (F := [(false, 8), (true, 16)]) (by simpa [Array.make] using And.intro h2 h3)) fun c hf =>
    spec_mono (single_spec c u) fun m hm => ⟨_, _, check_eq .., sends_coin hc h (by omega) rfl (.one seen a he hb) rfl
      (cut_narrow _).symm hm hf fun a => ?_⟩
  rw [hu, deref_val, hp.2 a, hq.2 a, pack_pair]

variable (hc : ChannelIs role true 0 ch H) (hd : LandedIs role l d x common) (ht : l.task = H.l.task) (ht' : l'.task = l.task) (s u c)
include hc hd ht ht'
omit ht ht' in
/-- Steps 3 and 5: the values of H, and the next coin. -/
theorem next_coin_spec {j} (h : Stands X role e H j) {by' cnt} (hf : l.fields = [.sum by' [(false, 8 * cnt)]]) (hcnt : cnt ≤ 6400) (a b : Usize)
    (ha : a.val + 8 * cnt ≤ 32 + 16 * H.l.task.plan.k1 + 16 * H.l.task.plan.k2) (hb : b.val ≤ 16) :
    engine.Engine.next_coin e ch d a b ⦃ r => (∃ v, r.2 = { e with h := v }) ∧ Summed role r.2 H.l.task H.l.party H.own cnt a.val (sumsOf (l'.common x s u c)) ∧
      ∃ (f : wire.Field) (p : alloc.vec.Vec U8), r.1.1.val = [f] ∧ r.1.2.val = [p] ∧ FieldIs H.l f (.list [(false, 8)]) ∧
        (Deals role H.l.task H.l.party → bytes p.val = MoulinHelped.pack [(false, 8)] (narrow (quadAt (own H.l.task.plan H.l.task H.l.party H.own) b.val, 0))) ⦄ := by
  unfold engine.Engine.next_coin
  have F := fits_of hc.group.sound h.small.plain.2
  refine spec_bind (hd.values_sum (L := fpLaws) side_p (n := 0#usize) (v := 0#usize) (by rw [hf]; rfl) rfl l' s u c) fun v hv => ?_
  have hv := (holdsIn_p.1 hv).fps
  refine spec_bind (deals_spec h.holds) fun bb hbb => ?_
  refine spec_bind (?_ : _ ⦃ (e' : engine.Engine) => (∃ v, e' = { e with h := v }) ∧
    Summed role e' H.l.task H.l.party H.own cnt a.val (sumsOf (l'.common x s u c)) ⦄) fun e' ⟨⟨w, ew⟩, hs⟩ => ?_
  · split
    · have dl : Deals role H.l.task H.l.party := by simp_all
      have lv : v.len.val = 8 * cnt := by simp [hv.1]
      refine spec_bind (own_values_spec h.holds a v.len (by rw [F.plain, lv]; omega)) fun ms hm => ?_
      rw [if_pos dl, lv] at hm
      refine spec_bind (quads_spec (s := v.deref) (by rw [deref_val]; exact hv) hm (by omega)) fun q hq =>
        (spec_ok _).2 ⟨⟨_, rfl⟩, fun _ => ⟨hq.1, fun m hm => ?_⟩⟩
      refine (congrArg (KIs _) (congrArg₂ (· + ·) ?_ ?_)).mp (hq.2 m hm)
      · rw [nth, dif_pos (lt_of_lt_of_le hm (hq.1.le.trans hcnt))]; exact congrArg ofCoords (funext fun k => by simp [skip, Form.span])
      · exact quadAt_congr fun k _ => by rw [Nat.add_assoc]
    · exact (spec_ok _).2 ⟨⟨e.h, rfl⟩, fun a => by simp_all⟩
  step as ⟨v2, h2⟩
  rw [d_val] at h2
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (coin_field_spec (l := H.l) hc.group rfl (F := [(false, 8)]) (by simpa [Array.make] using h2)) fun f hf' => ?_
  refine spec_bind (own_values_spec (e := e') (by rw [ew]; exact h.holds.of rfl rfl rfl rfl) b suite.D (by rw [F.plain, d_val]; omega)) fun ms hm => ?_
  rw [d_val] at hm
  refine spec_bind (?_ : _ ⦃ (p : alloc.vec.Vec U8) => Deals role H.l.task H.l.party →
    bytes p.val = MoulinHelped.pack [(false, 8)] (narrow (quadAt (own H.l.task.plan H.l.task H.l.party H.own) b.val, 0)) ⦄) fun p hp =>
    spec_bind (single_spec f p) fun m hm' => (spec_ok _).2 ⟨⟨w, ew⟩, hs, f, p, hm'.1, hm'.2, hf', hp⟩
  split_ifs at hm with dl
  · exact spec_mono (entry_p (hm.congr fun k hk => by simp [narrow, nth_quadAt _ _ hk]) (by omega)) fun r hr _ => hr
  · exact spec_mono (entry_p (n := 0) (z := 0) (hm ▸ Fps.nil _) (by omega)) fun r _ a => absurd a dl
/-- Step 2: the sums for the test of degrees, the joined claim and H of the first fold. -/
theorem join_step (h : Stands X role e H 1) (hn : n + 1 = H.l.n + 1) {a} (he : EngineAt role e H.l.task H.l.party H.own seen a [] 0 [] false)
    (hb : (seen.map (·.1.1.length)).sum ≤ H.l.task.plan.products) (hf : l.fields = [.list [(false, 8), (true, 16)]])
    (hw : H.why = if (coinOf H.l.task (l'.common x s u c).list).isSome then .badCoin else .inconsistent) (r) :
    engine.Engine.join (X := X.ext) e ch d ⦃ Gives X role H 1 (k1 H.l.task.plan H.l.task H.l.party seen n r (l'.common x s u c).list) ⦄ := by
  unfold engine.Engine.join
  have F := fits_of hc.group.sound h.small.plain.2; have := F.k; have big := Rust.usize_big
  have stop (hz : coinOf H.l.task (l'.common x s u c).list = none) : Gives X role H 1 (k1 H.l.task.plan H.l.task H.l.party seen n r (l'.common x s u c).list)
    (.Err .Inconsistent, e) := .inl ⟨by rw [k1, hz]; rfl, by rw [hw, hz]; rfl⟩
  refine spec_bind (coin_first X hd hc.group ht ht' hf s u c) ?_
  rintro _ (⟨rfl, hz⟩ | ⟨rp, rfl, f1, hp⟩)
  · rw [try_err, bind_tc_ok]; simp only [try_back, bind_tc_ok]; exact (spec_ok _).2 (stop hz)
  rw [try_ok, bind_tc_ok]
  refine spec_bind (coin_second X hd hc.group ht ht' hf s u c f1) ?_
  rintro _ (⟨rfl, hz⟩ | ⟨rq, ρ, rfl, hz, hq⟩)
  · rw [try_err, bind_tc_ok]; simp only [try_back, bind_tc_ok]; exact (spec_ok _).2 (stop hz)
  replace hp := hp ρ hz
  rw [try_ok, bind_tc_ok]
  refine pieces_at h.holds F fun k1 k2 ks eks e1 e2 => ?_
  rw [first_of eks, second_of eks]
  simp only [bind_tc_ok]
  erw [secret_new, bind_tc_ok]
  obtain ⟨f0, f1, ef⟩ := List.length_eq_two.1 e.fits.property
  refine spec_bind hc.is_party fun b hb' => ?_
  refine spec_bind (?_ : _ ⦃ (z : _ × Array (alloc.vec.Vec U8) 2#usize) => z.1 = e.kept ∧ ∃ a : alloc.vec.Vec U8, z.2.val = [a, f1] ∧ (role ≠ .follower →
    bytes a.val = MoulinHelped.pack [(false, 8), (true, 16)] (fitSum (H.l.task.plan.kept, H.l.task.plan.keptModQ) ρ (H.l.task.plan.points H.l.task H.l.party H.own true))) ⦄) ?_
  · split
    · have hr : role ≠ .follower := by simp_all
      have kp := h.holds.kept; rw [if_pos hr, F.kept] at kp
      rcases ek : e.kept with ⟨kP, kQ⟩
      dsimp only at kp; rw [ek] at kp
      simp only [Std.lift, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
      refine spec_bind (fit_p (n := (H.l.task.plan.kept, H.l.task.plan.keptModQ)) hp empty_val (by rw [deref_val]; exact kp.1)) fun v hv =>
        spec_bind (entry_p (s := alloc.vec.Vec.deref v) (by rw [deref_val]; exact hv) (by omega)) fun p hp' => ?_
      step
      step as ⟨s7, b7, e7, eb7⟩
      step as ⟨a3, e3⟩
      step as ⟨s8, b8, e8, eb8⟩
      refine spec_bind (fit_q (n := (H.l.task.plan.kept, H.l.task.plan.keptModQ)) hq empty_val (by rw [deref_val]; exact kp.2)) fun w hw' =>
        spec_bind (entry_q (s := alloc.vec.Vec.deref w) (by rw [deref_val]; exact hw') (by omega)) fun q hq' => ?_
      have e8 : s8 = p := by simp [e8, e3, eb7, ef]
      subst e8
      refine spec_bind (join_bytes s8 _ (by rw [deref_val, packed_le hp', packed_le hq']; decide)) fun y hy => (spec_ok _).2 ⟨rfl, y, ?_, fun _ => ?_⟩
      · simp [eb8, e3, eb7, ef]
      · rw [hy, deref_val, hp', hq', pack_pair]
    · exact (spec_ok _).2 ⟨rfl, f0, ef, fun a => by simp_all⟩
  rintro ⟨_, a1⟩ ⟨rfl, g0, eg, hg0⟩
  dsimp only at eg ⊢
  refine spec_bind (deals_spec (e := { e with fits := a1 }) (h.holds.of rfl rfl rfl rfl)) fun b1 hb1 => ?_
  refine spec_bind (?_ : _ ⦃ (z : coins.Work × Option relations.Claim × Array (alloc.vec.Vec U8) 2#usize × alloc.vec.Vec KP) =>
    z.1.plain = e.work.plain ∧ FitsAre role { e with fits := z.2.2.1 } H.l.task H.l.party H.own ρ ∧
    Joined role { e with claim := z.2.1 } H.l.task H.l.party H.own seen ρ ∧
    if Deals role H.l.task H.l.party then KsAre z.2.2.2.val (2 * H.l.task.plan.k1 - 2) fun m => H.l.task.plan.second.H
      (claim1 H.l.task.plan H.l.task H.l.party seen ρ H.own) (algebraMap Fp Kp (H.l.task.plan.second.at (m + 1))) else z.2.2.2.val = [] ⦄) ?_
  · split
    · have dl : Deals role H.l.task H.l.party := by simp_all
      have pl := (h.holds.plainP dl).holds
      simp only [Std.lift, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
      refine spec_bind (fit_p (n := ((H.l.task.plan.count H.l.task false).1 - 8, 0)) (z := H.l.task.plan.points H.l.task H.l.party H.own false) hp empty_val
        (by rw [deref_val, Nat.sub_add_cancel (by rw [F.plain]; dsimp only; omega)]; exact pl)) fun v hv =>
        spec_bind (entry_p (s := alloc.vec.Vec.deref v) (by rw [deref_val]; exact hv) (by omega)) fun p hp' => ?_
      step
      step as ⟨s5, b5, e5, eb5⟩
      step as ⟨a4, e4⟩
      obtain ⟨w, -⟩ := he.writing dl
      obtain ⟨r3, e3, -⟩ := spec_imp_exists default_spec
      simp only [core.mem.take, e3, bind_tc_ok]
      refine spec_bind (join_self w hp) fun cl ⟨h1, h2⟩ => ?_
      have ly : cl.y.val.length ≤ H.l.task.plan.k1 * H.l.task.plan.k2 := by
        rw [h2, w.y.length]
        refine le_trans ?_ (hb.trans F.cover)
        simp [Eng.pairsOf, pendOf, List.length_flatMap]
      refine spec_bind (first_products_spec _ F.sized (by simp [Array.make, e1, e2]) h1 ly) fun hh hhh => (spec_ok _).2
        ⟨rfl, ⟨g0, p, by simp [e4, eb5, eg], hg0, fun _ => hp'⟩, ?_, by rw [if_pos dl]; exact hhh⟩
      rw [Joined, if_pos dl]; exact ⟨cl, rfl, h1, ly⟩
    · have dl : ¬ Deals role H.l.task H.l.party := by simp_all
      exact (spec_ok _).2 ⟨rfl, ⟨g0, f1, eg, hg0, fun a => absurd a dl⟩, by rw [Joined, if_neg dl]; exact he.claim, by rw [if_neg dl]; rfl⟩
  rintro ⟨w, o, a2, h1⟩ ⟨p1, p2, p3, p4⟩
  dsimp only at p1 p2 p3 p4
  refine spec_bind (Pₘ := fun v => h1 = v) ((spec_ok _).2 rfl) ?_
  rintro _ rfl
  have := d_val
  step as ⟨i, ei⟩
  step as ⟨i1, ei1⟩
  step as ⟨i2, ei2⟩
  have hh : Holds role { e with work := w, claim := o, fits := a2 } H.l.task H.l.party H.own := h.holds.of rfl p1 rfl rfl
  have c2' : i2.val = 2 * H.l.task.plan.k1 - 2 := by omega
  refine spec_bind (masked_spec hc h.named h.small.plain (round_lt hc h) hh _ i i2 (by omega) (by rw [deref_val, c2']; exact p4)
    (by rw [F.plain]; dsimp only; omega)) fun m hm => (spec_ok _).2 (.inr ⟨_, _, m, by rw [Check.k1, hz]; rfl, rfl, ?_⟩)
  refine sends_sum hc (h.engine hh) (by omega) hn (.two seen ρ p2 p3) rfl fun H' b h1 h2 h3 => ?_
  have e8 : 8 * i2.val = 16 * H.l.task.plan.k1 - 16 := by omega
  rw [e8, round_val hc h, ← hn, show i.val = 24 by omega] at hm
  exact hm H' b h1 h2 h3
/-- Step 4: the first fold, and H of the second. -/
theorem fold_step (h : Stands X role e H 3) (hn : n + 3 = H.l.n + 1) (h1 : FitsAre role e H.l.task H.l.party H.own r₀)
    (h2 : Joined role e H.l.task H.l.party H.own seen r₀) (h3 : Summed role e H.l.task H.l.party H.own (2 * H.l.task.plan.k1 - 2) 24 τ₂)
    (hf : l.fields = [.list [(false, 8)]]) (hw : H.why = if (coinOf H.l.task (l'.common x s u c).list).isSome then .badCoin else .inconsistent) (r) :
    engine.Engine.fold (X := X.ext) e ch d ⦃ Gives X role H 3 (k3 H.l.task.plan H.l.task H.l.party seen n r₀ τ₂ r (l'.common x s u c).list) ⦄ := by
  unfold engine.Engine.fold
  have F := fits_of hc.group.sound h.small.plain.2; have := F.k; have big := Rust.usize_big; have := d_val
  refine spec_bind (coin_one X hd hc.group ht ht' hf s u c) ?_
  rintro _ (⟨rfl, hz⟩ | ⟨rp, ρ, rfl, hz, hp⟩)
  · rw [try_err, bind_tc_ok]; simp only [try_back, bind_tc_ok]
    exact (spec_ok _).2 (.inl ⟨by rw [k3, hz]; rfl, by rw [hw, hz]; rfl⟩)
  rw [try_ok, bind_tc_ok]
  refine pieces_at h.holds F fun k1 k2 ks eks e1 e2 => ?_
  erw [secret_new, bind_tc_ok]
  rw [first_of eks, second_of eks]
  simp only [bind_tc_ok, core.option.Option.take]
  set c3 := claim3 H.l.task.plan H.l.task H.l.party seen r₀ τ₂ ρ.1 H.own
  refine spec_bind (?_ : _ ⦃ (z : Array (alloc.vec.Vec KP) 2#usize × Array KP 1#usize × alloc.vec.Vec KP) =>
    Folded role { e with folded := z.1, z := z.2.1 } H.l.task H.l.party c3 ∧ if Deals role H.l.task H.l.party then KsAre z.2.2.val (2 * H.l.task.plan.k2)
      fun m => H.l.task.plan.fourth.H c3 (algebraMap Fp Kp (if m < 1 then m else m + 1 : ℕ)) else z.2.2.val = [] ⦄) ?_
  · unfold Joined at h2
    split_ifs at h2 ⊢ with dl
    swap
    · rw [h2]; exact (spec_ok _).2 ⟨fun a => absurd a dl, rfl⟩
    obtain ⟨cl, ec, hcl, ly⟩ := h2
    rw [ec]
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    step as ⟨i2, ei2⟩
    step as ⟨i3, ei3⟩
    have e2' : i2.val = 16 * H.l.task.plan.k1 + 8 := by rw [ei2, ei1, ei, e1, d_val]; ring
    have e3' : i3.val = 16 := by omega
    refine spec_bind (own_values_spec (e := { e with claim := none }) h.holds i2 i3 (by rw [F.plain]; dsimp only; omega)) fun pr hpr => ?_
    rw [if_pos dl, e2', e3'] at hpr
    refine spec_bind (at_fps hpr 0#usize (by simp)) fun x0 hx0 => spec_bind (at_fps hpr 1#usize (by simp)) fun y0 hy0 => ?_
    rw [quadAt_congr (g := own H.l.task.plan H.l.task H.l.party H.own) (b := 16 * H.l.task.plan.k1 + 8) fun k _ => by simp] at hx0
    replace hy0 := (congrArg (KIs y0) (quad_shift (own H.l.task.plan H.l.task H.l.party H.own) _ _ (16 * H.l.task.plan.k1 + 16) (by simp))).mp hy0
    refine spec_bind (first_fold_spec _ F.sized (by simp [Array.make, e1, e2]) hcl ly hp (pair := Array.make 2#usize [x0, y0])
        (pair_is hx0 hy0)) fun xy ⟨hx, hy⟩ => ?_
    obtain ⟨z0, ez, hz0⟩ := hcl.z
    obtain ⟨xs, ys, exy⟩ := List.length_eq_two.1 xy.property
    simp only [exy, List.getElem_cons_zero, List.getElem_cons_succ] at hx hy
    erw [one_of ez, bind_tc_ok]
    refine spec_bind (first_value_spec _ F.sized k1 e1 hp hz0 (h := alloc.vec.Vec.deref e.h) (by rw [deref_val]; exact h3 dl)) fun z1 hz1 => ?_
    step as ⟨a5, ea5⟩
    rw [first_of exy, second_of exy]
    simp only [bind_tc_ok]
    have cx : KsAre (show alloc.vec.Vec KP from xs).val (H.l.task.plan.k2 + 1) c3.x := ⟨hx.1, fun i hi => (congrArg (KIs _)
      (cons_folded H.l.task.plan.second _ _ τ₂ _ _ _ (hi.trans_eq hx.1)).1).mp (hx.2 i hi)⟩
    have cy : KsAre (show alloc.vec.Vec KP from ys).val (H.l.task.plan.k2 + 1) c3.y := ⟨hy.1, fun i hi => (congrArg (KIs _)
      (cons_folded H.l.task.plan.second _ _ τ₂ _ _ _ (hi.trans_eq hy.1)).2).mp (hy.2 i hi)⟩
    refine spec_bind (second_products_spec _ F.sized (x := alloc.vec.Vec.deref xs) (y := alloc.vec.Vec.deref ys)
      (by rw [deref_val]; exact cx) (by rw [deref_val]; exact cy)) fun hh hhh => (spec_ok _).2 ⟨fun _ => ⟨xs, ys, z1, exy, ?_, cx, cy, hz1⟩, hhh⟩
    obtain ⟨w, ew⟩ := List.length_eq_one_iff.1 (show Array KP 1#usize from e.z).property
    simp [ea5, ew]
  rintro ⟨a1, z, hh⟩ ⟨p1, p2⟩
  dsimp only at p1 p2
  refine spec_bind (Pₘ := fun v => hh = v) ((spec_ok _).2 rfl) ?_
  rintro _ rfl
  step as ⟨i, ei⟩
  step as ⟨i1, ei1⟩
  step as ⟨i2, ei2⟩
  step as ⟨i3, ei3⟩
  have e2' : i2.val = 16 * H.l.task.plan.k1 + 24 := by rw [ei2, ei1, ei, e1, d_val]; ring
  have e3' : i3.val = 2 * H.l.task.plan.k2 := by omega
  have hh' : Holds role { e with claim := none, folded := a1, z := z } H.l.task H.l.party H.own := h.holds.of rfl rfl rfl rfl
  refine spec_bind (masked_spec hc h.named h.small.plain (round_lt hc h) hh' _ i2 i3 (by omega) (by rw [deref_val, e3']; exact p2)
    (by rw [F.plain]; dsimp only; omega)) fun m hm => (spec_ok _).2 (.inr ⟨_, _, m, by rw [k3, hz]; rfl, rfl, ?_⟩)
  refine sends_sum hc (h.engine hh') (by omega) hn (.four seen r₀ τ₂ ρ.1 h1 p1) rfl fun H' b h1 h2 h3 => ?_
  rw [show 8 * i3.val = 16 * H.l.task.plan.k2 by omega, round_val hc h, ← hn, e2'] at hm
  exact hm H' b h1 h2 h3
/-- Step 6: the last list. -/
theorem last_step (h : Stands X role e H 5) (hn : n + 5 = H.l.n + 1) (h1 : FitsAre role e H.l.task H.l.party H.own r₀)
    (h2 : Folded role e H.l.task H.l.party (claim3 H.l.task.plan H.l.task H.l.party seen r₀ τ₂ r₁ H.own))
    (h3 : Summed role e H.l.task H.l.party H.own (2 * H.l.task.plan.k2) (16 * H.l.task.plan.k1 + 24) τ₄)
    (hf : l.fields = [.list [(false, 8)]]) (hw : H.why = if (coinOf H.l.task (l'.common x s u c).list).isSome then .badCoin else .inconsistent) (r) :
    engine.Engine.last e ch d ⦃ Gives X role H 5 (k5 H.l.task.plan H.l.task H.l.party seen r₀ τ₂ r₁ τ₄ r (l'.common x s u c).list) ⦄ := by
  unfold engine.Engine.last
  have F := fits_of hc.group.sound h.small.plain.2; have := F.k; have big := Rust.usize_big; have := d_val
  refine spec_bind (coin_one X hd hc.group ht ht' hf s u c) ?_
  rintro _ (⟨rfl, hz⟩ | ⟨rp, ρ, rfl, hz, hp⟩)
  · rw [try_err, bind_tc_ok]; simp only [try_back, bind_tc_ok]
    exact (spec_ok _).2 (.inl ⟨by rw [k5, hz]; rfl, by rw [hw, hz]; rfl⟩)
  rw [try_ok, bind_tc_ok]
  refine pieces_at h.holds F fun k1 k2 ks eks e1 e2 => ?_
  rw [second_of eks, bind_tc_ok]
  refine spec_bind (misses_spec hp k2 (by omega)) fun b hb => ?_
  simp only [e2, map_natCast] at hb
  rw [require_eq, bind_tc_ok]
  cases b
  · simp only [Bool.false_eq_true, if_false, try_err, bind_tc_ok, try_back]
    exact (spec_ok _).2 (.inl ⟨by rw [k5, hz]; exact if_neg (by simpa using hb), by rw [hw, hz]; rfl⟩)
  simp only [if_true, try_ok, bind_tc_ok]
  obtain ⟨f0, f1, ef, g0, g1⟩ := h1
  step as ⟨s0, back, es0, eback⟩
  have es0 : s0 = f0 := by simp [es0, ef]
  subst es0
  erw [take_secret, bind_tc_ok]
  have ea : (back (alloc.vec.Vec.new U8)).val = [alloc.vec.Vec.new U8, f1] := by simp [eback, ef]
  obtain ⟨a1, e1'⟩ : ∃ a1, a1 = back (alloc.vec.Vec.new U8) := ⟨_, rfl⟩
  rw [← e1'] at ea
  refine spec_bind (Pₘ := fun b1 => b1 = decide (Deals role H.l.task H.l.party)) (deals_spec (h.holds.of rfl rfl rfl rfl)) fun b1 hb1 => ?_
  erw [← e1']
  have hh : Holds role { e with fits := a1 } H.l.task H.l.party H.own := h.holds.of rfl rfl rfl rfl
  set gate := gateOf H.l.task.plan H.l.task H.l.party seen r₀ τ₂ r₁ τ₄ ρ.1
  refine spec_bind (?_ : _ ⦃ (p : alloc.vec.Vec U8) => role ≠ .follower → bytes p.val =
    MoulinHelped.pack ([(false, 8), (true, 16)] ++ if H.l.party ∈ H.l.task.dealers then [(false, 24), (false, 8)] else []) (gate H.own) ⦄) fun p hp' => ?_
  · split
    swap
    · have dl : ¬ Deals role H.l.task H.l.party := by simp_all
      exact (spec_ok _).2 fun a => by rw [if_neg fun b => dl ⟨a, b⟩, g0 a]; exact (gate_other ..).symm
    have dl : Deals role H.l.task H.l.party := by simp_all
    obtain ⟨xs, ys, z, exy, ez, hx, hy, hz'⟩ := h2 dl
    set c5 := claim5 H.l.task.plan H.l.task H.l.party seen r₀ τ₂ r₁ τ₄ ρ.1 H.own
    rw [first_of exy, second_of exy, second_of ea]
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Std.lift, secret_new]
    refine spec_bind (second_fold_spec _ F.sized hp (x := alloc.vec.Vec.deref xs) (by rw [deref_val]; exact hx)) fun a ha =>
      spec_bind (fp_to_vec _) fun v1 e1' => ?_
    refine spec_bind (second_fold_spec _ F.sized hp (x := alloc.vec.Vec.deref ys) (by rw [deref_val]; exact hy)) fun b hb' =>
      spec_bind (secret_extend _ (fun _ => rfl) v1 _ (by rw [e1']; simp; omega)) fun v2 e2' => ?_
    erw [one_of ez, bind_tc_ok]
    refine spec_bind (second_value_spec _ F.sized hp hz' (h := alloc.vec.Vec.deref e.h) (by rw [deref_val]; exact h3 dl)) fun w hw' =>
      spec_bind (secret_extend _ (fun _ => rfl) v2 _ (by rw [e2', e1']; simp; omega)) fun v3 e3' => ?_
    have hv : Fps (alloc.vec.Vec.deref v3).val 24 fun k => (ofP (flatten (nth ![c5.x 0, c5.y 0, c5.z])) k).1 := by
      rw [deref_val, e3', e2', e1']
      simp only [Array.val_to_slice]
      have zz : KIs w c5.z := by
        rw [show 2 * H.l.task.plan.k2 + 1 = 2 * (H.l.task.plan.k2 + 1) - 1 by omega] at hw'; exact hw'
      exact (((kis_fps ha).congr fun k hk => (by simpa [nth] using quads_at (nth ![c5.x 0, c5.y 0, c5.z]) 0 hk :
          flatten (nth ![c5.x 0, c5.y 0, c5.z]) k = nth (Check.coords (c5.x 0)) k).symm).append
        ((kis_fps hb').congr fun k hk => (quads_at (nth ![c5.x 0, c5.y 0, c5.z]) 1 hk).symm)).append
        ((kis_fps zz).congr fun k hk => (quads_at (nth ![c5.x 0, c5.y 0, c5.z]) 2 hk).symm)
    refine spec_bind (entry_p hv (by omega)) fun q hq => spec_bind (join_bytes s0 _ (by
      rw [deref_val, packed_le hq, packed_le (g0 dl.1)]; decide)) fun y hy' => ?_
    have ly := congrArg List.length hy'
    rw [bytes_length, List.length_append, deref_val, hq, g0 dl.1, Byte.pack_length, Byte.pack_length] at ly
    refine spec_mono (join_bytes y _ (by rw [deref_val, ly, packed_le (g1 dl)]; decide)) fun y' hy'' _ => ?_
    rw [hy'', hy', deref_val, deref_val, hq, g0 dl.1, g1 dl, if_pos dl.2, List.append_assoc]
    exact (gate_dealer _ _ _ _ _ _ _ _ _ dl.2).symm
  simp only [Std.lift, bind_tc_ok]
  step as ⟨v, hv⟩
  step as ⟨v1, hv1⟩
  rw [d_val] at hv; rw [dq_val] at hv1
  set H' := H.sent' (lists H.l.party H.l.task.parties H.l.task.parties gate)
  have ko : H.l.task.holders.sort (· ≤ ·) = H.l.task.partyList := by
    have := h.small.plain.1
    rcases et : H.l.task with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> first | rfl | (rw [et] at this; cases this)
  refine spec_bind (echo_spec (l := H'.l) hc.group (w := "gate") (F := [(false, 8), (true, 16)]) (show _ = text "gate" ++ [] by decide)
    (by simpa [Array.make] using And.intro hv hv1)) fun fd hfd => spec_bind hc.group.dealers_spec fun D hD => ?_
  step as ⟨i1, ei1⟩
  step as ⟨v3, hv3⟩
  step as ⟨v4, hv4⟩
  rw [show i1.val = 24 by omega] at hv3; rw [d_val] at hv4
  refine spec_bind (and_spec (l := H'.l) hc.group.sound hfd (by simp) (more := [(false, 24), (false, 8)])
    (by rw [deref_val, if_pos (show H'.l.task.slots = 0 from h.small.plain.1)]; exact hD) (by simpa [Array.make] using And.intro hv3 hv4) (by simp)) fun f hf' =>
    spec_bind (single_spec f p) fun m hm => (spec_ok _).2 (.inr ⟨_, _, m, by rw [k5, hz]; exact if_pos (hb.1 rfl), rfl, ?_⟩)
  have en : (Field.echo "gate" H.l.task.partyList H.l.task.partyList [(false, 8), (true, 16)] [(false, 24), (false, 8)]).entry H.l.task H.l.party =
    [(false, 8), (true, 16)] ++ if H.l.party ∈ H.l.task.dealers then [(false, 24), (false, 8)] else [] := by simp only [Field.entry, h.small.plain.1, if_true]
  refine sends hc (h.engine hh) (by omega) hn .six rfl rfl rfl ⟨?_, ?_⟩ (fun _ i a => mem_olds.1 a) (by simp) fun _ a => ?_
  · rw [hm.1]; exact .cons (ko ▸ hf') .nil
  · rw [hm.2]
    refine .cons (fun a b => (hp' a).trans ?_) .nil
    show _ = MoulinHelped.pack _ (if H.l.party ∈ H.l.task.parties then _ else _)
    rw [if_pos (show H.l.party ∈ H.l.task.parties from mem_olds.1 b)]
    exact congrArg (MoulinHelped.pack · _) en.symm
  · have a : H.l.party ∈ H.l.task.parties := by simpa [lists] using a
    refine ⟨rfl, by simp, mem_olds.2 a, ?_⟩
    simp only [lists, if_pos a, en]
    refine (cut_gate ..).symm.trans (congrArg (cut · _) ?_)
    split <;> rfl
end Refine.Helped.Check
