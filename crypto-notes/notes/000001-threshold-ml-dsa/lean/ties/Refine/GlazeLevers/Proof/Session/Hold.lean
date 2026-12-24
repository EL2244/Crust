import Refine.GlazeLevers.Proof.Session.Small
import Refine.GlazeSamples.Proof.Session
/-! # The values at the places toward each partner -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64)
open GlazeLasting hiding degree_val Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val others_at others_count partners_at others_spec partners_spec admitted_spec passed_spec admits_inside turn_gate stopped went ended upload uploaded toward_spec
open GlazeLevers.Sums
open GlazeSamples (Loaded Macs IsLoaded IsWrite modQ onQ Bigs spanned Wide.Laws Packed.Laws Beside.Laws Load.Laws Tags.Laws Tags.Joins Inner.Laws Inner.Columns)
open GlazeSamples.Session (committed context packed holds_map short_of serves_of within_self own_rank error_spec tossed_val)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend Word)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big)
open GlazeLasting.Draws (chain near)
open moulin_mpc.ring.int192 (I192)
set_option linter.unusedSectionVars false

theorem lanes_five : session.LANES.val = 5 := by simp [session.LANES]
theorem claims_three : session.CLAIMS.val = 3 := by simp [session.CLAIMS]
variable [X : glaze_lasting_levers.Ext] [Arith.Laws] [Streams.Laws] [Class.Laws]
/-- The mask Y of lane l in group g. -/
def mask (c : Kind) (key : Common.Bytes) (g l : ℕ) : ZQ := ((near (chain key "g" g c.lane.1 c.lane.2 5)[l]! 0 : ℤ) : ZQ)
theorem masks_spec [Streams.Wide] {d key} (hk : DrawsIs d key) (s : session.Session) (groups : Usize) (hg : groups.val ≤ 64) (v : alloc.vec.Vec zq.Zq) (lv : v.val.length = 5 * groups.val)
    {c} (hc : c = kind s.plan.class) :
    session.Session.hold_loop0 ⟨0#usize, groups⟩ s.pairs s.plan.class s.plan.samples s.plan.products s.plan.last s.plan.groups s.load s.sid s.weighed s.stage s.draws s.vectors
      s.weights s.keyed s.rest s.ct s.phase s.slots s.products s.y s.z s.matrix s.early s.pads s.held s.tags s.keys s.verdict s.spent d v ⦃ r => r.val.length = 5 * groups.val ∧ ∀ i < 5 * groups.val, IsZ r.val[i]! (mask c key (i / 5) (i % 5)) ⦄ := by
  have := big_size; have := lanes_five
  unfold session.Session.hold_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec zq.Zq) => r.val.length = 5 * groups.val ∧ ∀ i < 5 * k, IsZ r.val[i]! (mask c key (i / 5) (i % 5))) _ _ _ _ (by simp)
    ⟨lv, by simp⟩ ?_ ?_
  · rintro j it it' m hj e ⟨h1, h2⟩
    simp only [session.Session.hold_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, session.Session.constants]
    refine spec_bind (class_spec _) fun ch hch => spec_bind (Streams.Wide.chain j _ hk (spells _ (by simp)) (hc ▸ hch.2.2.2.2.2.2.1) (by omega)) fun g ⟨hg, sg⟩ => ?_
    rw [lanes_five] at hg
    have lg : g.val.length = 5 := by simpa [chain_length] using congrArg List.length hg
    unfold session.Session.hold_loop0_loop0
    refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec zq.Zq) => r.val.length = 5 * groups.val ∧ ∀ i < 5 * j.val + k, IsZ r.val[i]! (mask c key (i / 5) (i % 5)))
      (fun r => r.val.length = 5 * groups.val ∧ ∀ i < 5 * (j.val + 1), IsZ r.val[i]! (mask c key (i / 5) (i % 5))) _ _ _ (by simp) ⟨h1, h2⟩ ?_ ?_)
      fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    · rintro l it it' r hl e ⟨g1, g2⟩
      simp only [session.Session.hold_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, secret_mut]
      step as ⟨a, ha⟩
      refine spec_bind (Streams.Laws.near a MoulinUnaided.fp_zero ((sg a (ha ▸ List.getElem_mem _)).trans_lt ((hc ▸ (kind_sizes _).2.2.2.1).trans (by norm_num)))) fun b hb =>
        spec_bind (Arith.Laws.from_big b) fun z hz => ?_
      have : session.LANES.val * j.val = 5 * j.val := by rw [lanes_five]
      step as ⟨u, hu⟩; step as ⟨t, ht⟩
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, by simp [hback, g1], fun i hi => ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq, set_get _ (by omega)]
      split
      · next c => rw [show i / 5 = j.val by omega, show i % 5 = l.val by omega, mask, ← get_of_map hg (by omega), ← ha, ← hb]; exact hz
      · exact g2 i (by omega)
    · rintro it it' r e g
      simp only [session.Session.hold_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [lanes_five] at g⟩
  · intro it it' v e h
    simp only [session.Session.hold_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
omit [Streams.Laws] in
theorem add_spec {c key} (p : session.Plan) (masks v : alloc.vec.Vec zq.Zq) (g : Usize) {n A T} (hg : g.val < n) (hn : n ≤ 64) (lm : masks.val.length = 5 * n)
    (hm : ∀ i < 5 * n, IsZ masks.val[i]! (mask c key (i / 5) (i % 5))) (hv : AreZ v.val (A ++ T)) (la : A.length = (planOf p).first g.val) (lt : T.length = 10) :
    session.Session.hold_loop1_loop1_loop0 ⟨0#usize, session.LANES⟩ p.class p.samples p.products p.last p.groups masks v g ⦃ r =>
      AreZ r.val (A ++ T.mapIdx fun l x => if l < 5 then x + mask c key g.val l else x) ⦄ := by
  have := big_size; have := lanes_five
  unfold session.Session.hold_loop1_loop1_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec zq.Zq) => AreZ r.val (A ++ T.mapIdx fun l x => if l < k then x + mask c key g.val l else x)) _ _ _ _ (by simp)
    (by simpa [List.mapIdx_eq_zipIdx_map, Function.comp_def] using hv) ?_ ?_
  · intro l it it' r hl e h
    have lr : r.val.length = (planOf p).first g.val + 10 := by simpa [la, lt] using h.length
    simp only [session.Session.hold_loop1_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, secret_mut]
    refine spec_bind (first_spec p g (by omega)) fun a ha => ?_
    have := hv.length; have := v.property
    step as ⟨b, hb⟩; step as ⟨z, back, hz, hback⟩
    have : session.LANES.val * g.val = 5 * g.val := by rw [lanes_five]
    step as ⟨c, hc⟩; step as ⟨t, ht⟩; step as ⟨z1, hz1⟩
    have m1 := hm t.val (by omega)
    rw [getElem!_pos masks.val _ (by omega), ← hz1, show t.val / 5 = g.val by omega, show t.val % 5 = l.val by omega] at m1
    refine spec_bind (Arith.Laws.add_assign (hz ▸ h.get (by omega)) m1) fun z2 h3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    refine (h.set h3 b.val).congr ?_
    rw [show b.val = A.length + l.val by omega, List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left]
    refine congrArg _ (List.ext_getElem (by simp) fun k p q => ?_)
    have q : k < 10 := by simpa [lt] using q
    by_cases c : l.val = k
    · subst c; simp [lt, q]
    · simp [List.getElem_set_ne c, show k ≤ l.val ↔ k < l.val by omega]
  · intro it it' r e h
    simp only [session.Session.hold_loop1_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [lanes_five] at h⟩

omit [Streams.Laws] [Class.Laws] in
theorem values_loop (y : alloc.vec.Vec I192) (v : alloc.vec.Vec zq.Zq) (hv : v.val = []) :
    session.Session.hold_loop1_loop0 ⟨0#usize, y.len⟩ y v ⦃ r => AreZ r.val ((y.val.map big).map Int.cast) ⦄ := by
  have := y.property
  unfold session.Session.hold_loop1_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec zq.Zq) => AreZ r.val (((y.val.take k).map big).map Int.cast)) _ _ _ _ (by simp) (by simp [hv, AreZ.empty]) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < y.val.length := by simpa using hi
    have lr : r.val.length = i.val := by rw [hr.length]; simp; omega
    simp only [session.Session.hold_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
    step as ⟨a, ha⟩
    refine spec_bind (Arith.Laws.from_big a) fun z hz => spec_bind (secret_push _ r z (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h', List.take_succ_eq_append_getElem hi, List.map_append, List.map_append, ← ha]
    exact hr.push hz
  · intro it it' r e hr
    simp only [session.Session.hold_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩
variable {s : session.Session} {σ : Sess}
theorem hold_spec [Streams.Wide] {d key} (hk : DrawsIs d key) (hp : PairsIs s.pairs σ.pairs) (hq : planOf s.plan = σ.plan) (fp : σ.plan.groups ≤ 64)
    (hd : AreZ s.pads.val σ.pads) (ld : σ.pads.length = σ.size * σ.plan.pads) (hy : s.y.val.map big = σ.y) (ly : σ.y.length = σ.plan.rows) (none : s.held.val = []) :
    Runs (s.hold d) ((List.range σ.others.length).mapM fun k => values σ key σ.others[k]!) fun r H => ∃ v, r = { s with held := v } ∧
      List.Forall₂ (fun (v : alloc.vec.Vec _) x => AreZ v.val x) v.val H ∧ H.length = σ.others.length ∧ ∀ x ∈ H, x.length = σ.plan.rows + σ.plan.handed := by
  have := big_size; have := lanes_five; have := claims_three; have := tossed_val; have small := sess_small σ
  obtain ⟨c, ec⟩ : ∃ c, c = σ.kind := ⟨_, rfl⟩
  have pl : σ.pairs.place < σ.size := hp.2.2.2.2.1; have few : σ.size ≤ 32 := hp.2.2.2.1; have cn := others_count pl; have q := Session.PairsIs.at hp
  have eg : s.plan.groups.val = σ.plan.groups := congrArg Plan.groups hq
  have ep : σ.plan.pads = 6 + 10 * σ.plan.groups := rfl
  unfold session.Session.hold
  refine Runs.step (spec_mono (others_spec hp) fun o ho => Runs.step ?_)
  have lo := Session.nats_length ho
  have : session.LANES.val * s.plan.groups.val = 5 * s.plan.groups.val := by rw [lanes_five]
  step as ⟨cc, hc⟩
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨hz, _⟩ => ?_)
  simp only [secret_new, bind_tc_ok]
  refine Runs.step (spec_mono (masks_spec hk s _ (by omega) z (by simp [hz]; omega) (c := c) (by rw [ec, Sess.kind, ← hq]; rfl)) fun masks ⟨lm, hm⟩ => ?_)
  rw [List.range_eq_range']
  unfold session.Session.hold_loop1
  refine runs_last (Q := fun (r : glaze_lasting.pairs.Pairs × alloc.vec.Vec (alloc.vec.Vec zq.Zq)) H => r.1 = s.pairs ∧
      List.Forall₂ (fun (v : alloc.vec.Vec _) x => AreZ v.val x) r.2.val H ∧ H.length = σ.others.length ∧ ∀ x ∈ H, x.length = σ.plan.rows + σ.plan.handed)
    (GlazeJoined.Pooled.Sn.runs_each _ _ (fun (v : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) H => List.Forall₂ (fun (v : alloc.vec.Vec _) x => AreZ v.val x) v.val H ∧
      ∀ x ∈ H, x.length = σ.plan.rows + σ.plan.handed) _ 0#usize _ _ (by simp [lo]) _ ⟨none ▸ .nil, nofun⟩ ?_ ?_) ?_
  · rintro k it it' v H ek lt e ⟨q1, q2⟩
    have ek : k.val = H.length := by simpa using ek
    have lv := q1.length_eq; have oa := others_at (σ := σ) (k := k.val) (by omega)
    simp only [session.Session.hold_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, secret_new]
    refine Runs.step (spec_mono (first_spec s.plan _ (by omega)) fun n _ => Runs.step (spec_mono (values_loop s.y _ (with_capacity_val _)) fun v1 h1 => ?_))
    rw [hy] at h1
    have l1 : v1.val.length = σ.plan.rows := by simpa [ly] using h1.length
    refine Runs.step (spec_mono (pads_spec s.plan (eg ▸ fp)) fun w hw => Runs.step ?_)
    rw [hq] at hw
    step as ⟨j, hj⟩
    have ej : j.val = σ.others[k.val]! := hj ▸ nats_get ho _
    have b : σ.plan.pads * (j.val + 1) ≤ σ.plan.pads * σ.size := Nat.mul_le_mul_left _ (by omega)
    have c' : σ.plan.pads * σ.size ≤ 646 * 32 := Nat.mul_le_mul (by omega) few
    have lp := hd.length
    rw [Nat.mul_succ] at b; rw [Nat.mul_comm] at ld
    have : w.val * j.val = σ.plan.pads * j.val := by rw [hw]
    refine Runs.step ?_; step as ⟨t, ht⟩
    refine Runs.step ?_; step as ⟨x, hx, lx⟩
    refine Runs.step ?_; step as ⟨six, h6⟩
    refine Runs.step ?_; step as ⟨x6, hx6, lx6⟩
    · simp at lx ⊢; omega
    have hz' : AreZ x6.val ((σ.pads.drop (σ.plan.pads * σ.others[k.val]!)).take 6) := by
      rw [hx6, hx, ← ej, ← this, ← ht, List.slice, List.drop_zero, show six.val - 0 = 6 by omega]; exact (hd.drop _).take _
    have l6 : x6.val.length = 6 := by simp at lx6; omega
    refine Runs.step (spec_mono (secret_extend _ (fun _ => rfl) v1 x6 (by omega)) fun v2 h2 => Runs.step ?_)
    step as ⟨j', hj'⟩
    obtain rfl : j' = j := hj'.trans hj.symm
    unfold Sess.size at oa
    refine Runs.step ?_; step as ⟨p, hp'⟩
    have un := Streams.Laws.uniform_q p glaze_lasting_samples.params.TOSSED hk (words "cm" (by simp))
    rw [tossed_val, show p.val = σ.pairs.set[σ.others[k.val]!]! by rw [hp', Session.PairsIs.get hp, ej]] at un
    unfold values
    rw [← ec]
    refine Runs.bind un fun u U _ ⟨hu, lu⟩ => Runs.some ?_
    have lu' := hu.length
    refine spec_bind (secret_extend _ (fun _ => rfl) v2 _ (by simp [h2]; omega)) fun v3 h3 => ?_
    have a3 : AreZ v3.val (σ.y.map Int.cast ++ (σ.pads.drop (σ.plan.pads * σ.others[k.val]!)).take 6 ++ U) := by rw [h3, h2, deref_val]; exact (h1.append hz').append hu
    generalize hA : σ.y.map Int.cast ++ (σ.pads.drop (σ.plan.pads * σ.others[k.val]!)).take 6 ++ U = A at a3 ⊢
    have lA : A.length = σ.plan.rows + 8 := by rw [← a3.length, h3, h2]; simp; omega
    let G (g : ℕ) := (σ.toward σ.others[k.val]! g).mapIdx fun l x => if l < 5 then x + mask c key g l else x
    unfold session.Session.hold_loop1_loop1
    refine spec_bind (index_loop _ (fun g (r : alloc.vec.Vec zq.Zq) => AreZ r.val (A ++ (List.range g).flatMap G) ∧ r.val.length = σ.plan.rows + 8 + 10 * g)
      (fun r => AreZ r.val (A ++ (List.range σ.plan.groups).flatMap G) ∧ r.val.length = σ.plan.rows + 8 + 10 * σ.plan.groups) _ _ _ (by simp)
      ⟨by simpa using a3, by rw [a3.length, lA]; rfl⟩ ?_ ?_) fun v4 ⟨h4, l4⟩ => spec_bind (push_val _ _ (by omega)) fun v' hv' =>
      (spec_ok _).2 ⟨_, rfl, hv' ▸ List.rel_append q1 (.cons h4 .nil), List.forall_mem_append.2 ⟨q2, List.forall_mem_singleton.2 ?_⟩⟩
    · rintro g it it' r hg e ⟨g1, g2⟩
      simp only [session.Session.hold_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨j2, hj2⟩
      obtain rfl : j2 = j' := hj2.trans hj.symm
      refine spec_bind (toward_spec (s := { s with held := v }) hq fp few hd (Nat.mul_comm _ _ ▸ ld) j2 g (by unfold Sess.size; omega) (by omega)) fun y ⟨hy', ly'⟩ =>
        spec_bind (secret_extend _ (fun _ => rfl) r y (by omega)) fun r1 e1 => ?_
      refine spec_bind (add_spec s.plan masks r1 g (n := s.plan.groups.val) hg (by omega) lm hm (e1 ▸ g1.append hy') (by rw [← g1.length, g2, hq]; rfl) (hy'.length ▸ ly')) fun r2 e2 =>
        (spec_ok _).2 ⟨_, rfl, by rw [List.range_succ, List.flatMap_append, ← List.append_assoc, List.flatMap_singleton]; rw [ej] at e2; exact e2, ?_⟩
      rw [e2.length, List.length_append, ← g1.length, List.length_mapIdx, ← hy'.length]; omega
    · rintro it it' r e g
      simp only [session.Session.hold_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, eg ▸ g⟩
    · show (A ++ (List.range σ.plan.groups).flatMap G).length = _
      rw [← h4.length, l4, Plan.handed]; omega
  · rintro it it' v H e lt ⟨q1, q2⟩
    simp only [session.Session.hold_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, q1, lt, q2⟩
  rintro ⟨_, v⟩ H _ ⟨rfl, g⟩
  exact (spec_ok _).2 ⟨v, rfl, g⟩

end Refine.GlazeLevers.Session
