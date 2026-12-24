import Refine.GlazeLevers.Proof.Check.Same
import Refine.GlazeSamples.Proof.Check
import Refine.GlazeLevers.Proof.Plan.Sizes
/-! # Partners, groups and sums -/
noncomputable section
namespace Refine.GlazeLevers.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical Finset
open glaze_lasting (zq.Zq error.Abort)
open Glaze (F Runs)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Moulin (secret_deref secret_deref_mut secret_new)
open GlazeSamples (Loaded IsLoaded IsWrite IsToward IsOn Load.Laws Packed.Laws Tags.Joins hashed dot)
open GlazeSamples.Check (Call Read Tested lane_step lane_end powers_of toward_spec hashed_length)
open GlazeLasting (ZQ IsZ AreZ Alike PairsIs outcome need due packZ isZ_zero check_eq need_then need_ok need_pos need_neg branch_ok branch_err residual_err others_mem others_length)
open GlazeLasting.Check (Claim ClaimsAre Few PowersAre timesX joined inner lanes weights target context held_iff held_length held_get held_set rel_get rel_push
  range_map_succ vec_at vec_mut vec_at' vec_mut' slice_at range_set range_at set_z zclone to_vec_of take_succ! nats_at deref_z or_zero gate alike_of check_alike go_opt)

/-- Partner k of an admitted session. -/
theorem partner_of {s σ L l} (h : SessionIs s σ) (hl : IsLoaded L l) (on : σ.On l) (ad : σ.admitted l = .ok ()) {k} (hk : k < σ.others.length) :
    let o := σ.others[k]!; let j := σ.pairs.set[o]!
    o < σ.size ∧ j < l.store.n ∧ j ≠ l.store.party ∧ σ.partners[k]! = j := by
  obtain ⟨-, rise, -, -, pl, -⟩ := h.pairs
  have m : σ.others[k]! ∈ σ.others := by rw [getElem!_pos _ k hk]; exact List.getElem_mem _
  obtain ⟨lt, ne⟩ := others_mem.1 m
  obtain ⟨same, -, inside⟩ := GlazeSamples.Load.admits_ok.1 ad
  refine ⟨lt, by rw [getElem!_pos σ.pairs.set _ lt]; exact (inside _ (List.getElem_mem _)).1, ?_, by simp [Sess.partners, hk]⟩
  rw [on same.symm, GlazeLasting.Pairs.party, getElem!_pos σ.pairs.set _ lt, getElem!_pos σ.pairs.set _ pl]
  exact fun e => ne ((List.Nodup.getElem_inj_iff (rise.imp Nat.ne_of_lt)).1 e)
theorem weight_at {s σ} (h : SessionIs s σ) (i : Usize) (hi : i.val < σ.size) :
    ∃ z, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) s.weights i = ok z ∧ IsZ z σ.weights[i.val]! := by
  have : i.val < s.weights.val.length := by rwa [h.residues.1.length, h.fine.lasting.1]
  exact ⟨_, vec_at _ _ this, h.residues.1.get this⟩
theorem toward_length {σ : Sess} (h : σ.Fine) {j g} (hj : j < σ.size) (hg : g < σ.plan.groups) : (σ.toward j g).length = 10 := by
  have a : σ.plan.pads * (j + 1) ≤ σ.plan.pads * σ.size := Nat.mul_le_mul_left _ hj
  have b : σ.plan.pads = 6 + 10 * σ.plan.groups := rfl
  simp only [Sess.toward, List.length_take, List.length_drop, h.lasting.2.2.2, Nat.mul_comm σ.size, Nat.mul_succ] at a ⊢
  omega
theorem group_length {σ : Sess} {g : ℕ} {v : List ZQ} (hv : v.length = σ.plan.rows + σ.plan.handed) (hg : g < σ.plan.groups) : (ofGroup σ g v).length = 10 := by
  simp only [ofGroup, Plan.first, Plan.handed, List.length_take, List.length_drop, hv]; omega
theorem whole {σ : Sess} (h : σ.Fine) : 256 ∣ σ.plan.n ∧ σ.plan.n ≤ 65536 := by have := Sums.fits_small h.plan; omega
theorem adjoint_length (k A g) : (GlazeLasting.Ring.text.adjoint k A g).length = 256 * k := by
  simp [GlazeLasting.Ring.text, GlazeLasting.Ring.flip, GlazeLasting.Ring.backward, GlazeLasting.Ring.each]
theorem unspent_spec {s σ} (h : SessionIs s σ) (g : Usize) : check.Session.unspent s g ⦃ b => b = true ↔ g.val < σ.plan.groups ∧ ¬ σ.spent.testBit g.val ⦄ := by
  have eg : s.plan.groups.val = σ.plan.groups := by rw [← h.plan]; rfl
  have := h.fine.plan.2.2.2.1
  unfold check.Session.unspent
  split
  · next c =>
    have c' : g.val < σ.plan.groups := eg ▸ c
    step as ⟨i, hi⟩
    simp only [lift, bind_tc_ok, spec_ok, decide_eq_true_eq, c', true_and, UScalar.eq_equiv, UScalar.val_and, hi, h.numbers.2.2, Nat.testBit]
    simp [Nat.and_comm]
  · next c => exact (spec_ok _).2 (by simp only [Bool.false_eq_true, false_iff]; exact fun d => c (eg ▸ d.1 :))

variable [Ext] [GlazeLasting.Arith.Laws] [Class.Laws] [B : Session.Base]
omit [GlazeLasting.Arith.Laws] B in
theorem of_group_spec {σ : Sess} (s : session.Session) (x : Slice zq.Zq) {v} (hq : planOf s.plan = σ.plan) (hx : AreZ x.val v) (lv : v.length = σ.plan.rows + σ.plan.handed) (g : Usize)
    (hg : g.val < σ.plan.groups) (few : σ.plan.groups ≤ 64) :
    check.Session.of_group s x g ⦃ r => AreZ r.val (ofGroup σ g.val v) ⦄ := by
  have := hx.length; have := usize_big
  unfold check.Session.of_group
  refine spec_bind (Sums.first_spec _ g (by omega)) fun a ha => ?_
  step as ⟨i, hi⟩
  refine spec_bind (Sums.first_spec _ i (by omega)) fun b hb => ?_
  rw [hq] at ha hb
  have e := ha
  simp only [Plan.first, Plan.handed] at e hb lv
  step as ⟨r, hr, _⟩
  rw [hr, List.slice, show b.val - a.val = 10 by omega, ha]
  exact (hx.drop _).take _
omit [Class.Laws] B in
theorem sums_spec {n c C} (hc : CallIs n c C) (fresh : Slice zq.Zq) {u} (hu : AreZ fresh.val u) (lu : u.length = 10) {w a} (hw : IsZ w a) (x : Slice zq.Zq) {v}
    (hv : AreZ x.val v) (lv : v.length = 8192) : check.Call.sums c fresh w x ⦃ r => AreZ r.val (C.sums u a v) ⦄ := by
  have hp := (powers_of hc.beta.2).1 hc.beta.1
  have five := hc.beta.2
  have ll : C.lasting.length = 5 := by simpa using congrArg List.length hc.lasting.2
  have lc := hc.lasting.1.length_eq
  have lx := hv.length
  have := lanes_val
  unfold check.Call.sums check.Call.sums_loop GlazeSamples.Check.Call.sums
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (zclone _)) fun o ho => ?_
  simp only [secret_new, bind_tc_ok]
  refine index_loop _ (fun i (r : alloc.vec.Vec zq.Zq) => AreZ r.val ((List.range 5).map fun l => if l < i then joined C.beta u l + a * dot C.lasting[l]! v else 0))
    _ _ _ _ (by simp) (by rw [ho.1, this]; exact (AreZ.replicate isZ_zero 5).congr (by simp [List.range_succ])) ?_ ?_
  · intro i it it' y hi e t
    have hy : i.val < y.val.length := by rw [t.length]; simp; omega
    have hl : i.val < c.lasting.val.length := by omega
    have q := rel_get hc.lasting.1 hl
    have lq : C.lasting[i.val]!.length = 8192 := by
      have := List.getElem_of_eq hc.lasting.2 (i := i.val) (by simp; omega)
      rw [getElem!_pos C.lasting _ (by omega)]; simpa only [List.getElem_map, List.getElem_replicate] using this
    have := q.length
    simp only [check.Call.sums_loop.body, e, bind_tc_ok, uncurry_apply_pair, joined_eq, vec_at c.lasting i hl, secret_deref_mut, vec_mut y i hy]
    refine spec_bind (GlazeLasting.Check.joined_spec _ (by simpa using hp) fresh hu (by omega) i (by omega)) fun z hz => ?_
    refine spec_bind (GlazeLasting.Arith.Laws.dot _ x (deref_z q) hv (by simp; omega) (by simp; omega)) fun z1 h1 => ?_
    refine spec_bind (GlazeLasting.Arith.Laws.mul hw h1) fun z2 h2 => spec_bind (GlazeLasting.Arith.Laws.add hz h2) fun z3 h3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    refine (set_z t (h3.congr ?_) i).congr (lane_step ..)
    simp [dot, this]
  · intro it it' y e t
    simp only [check.Call.sums_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, t.congr (by rw [this]; exact lane_end ..)⟩
omit [Class.Laws] B in
theorem add_spec (x y : Slice zq.Zq) {f : ℕ → ZQ} {v} (hx : AreZ x.val ((List.range 5).map f)) (hy : AreZ y.val v) (lv : v.length = 5) :
    check.add x y ⦃ r => AreZ r.val ((List.range 5).map fun l => f l + v[l]!) ⦄ := by
  have := lanes_val; have := hy.length
  unfold check.add check.add_loop
  refine index_loop _ (fun i (r : Slice zq.Zq) => AreZ r.val ((List.range 5).map fun l => if l < i then f l + v[l]! else f l)) _ _ _ _ (by simp) (by simpa using hx) ?_ ?_
  · intro i it it' u hi e t
    have hu : i.val < u.val.length := by rw [t.length]; simp; omega
    have a := t.get hu
    rw [range_at _ (by omega), if_neg (by omega)] at a
    simp only [check.add_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨z, back, hz, hb⟩
    simp only [slice_at y i (by omega), bind_tc_ok]
    refine spec_bind (GlazeLasting.Arith.Laws.add_assign (hz ▸ a) (hy.get (by omega))) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hb, Slice.set_val_eq]
    exact (t.set ho _).congr (lane_step ..)
  · intro it it' u e t
    simp only [check.add_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, t.congr (by rw [‹session.LANES.val = 5›]; exact lane_end ..)⟩
omit [Class.Laws] B in
theorem due_spec [J : Tags.Joins] {n c C} (hc : CallIs n c C) (few : n ≤ 32) (k : Usize) (hk : k.val + 1 < n) {w a} (hw : IsZ w a) {o p} (ho : IsOn o p)
    (hd : p.digits.length = 20 ∧ ∀ x ∈ p.digits, -1024 ≤ x ∧ x < 1024) (ok : p.keys.Ok) (y : Slice zq.Zq) {v} (hy : AreZ y.val v) (lv : v.length = 5) :
    check.Call.due c k w o y ⦃ r => AreZ r.val ((C.sums ((C.keys.drop (10 * k.val)).take 10) a p.keys.joined).mapIdx fun l x => x - p.digit * v[l]!) ⦄ := by
  have five := lanes_val; have := hy.length; have := usize_big; have := hc.keys.1.length; have := hc.keys.2
  unfold check.Call.due check.Call.due_loop
  simp only [secret_deref, bind_tc_ok]
  step as ⟨i, hi⟩
  rw [five] at hi
  have : i.val * k.val = 10 * k.val := by rw [hi]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have : i2.val * i3.val = 10 * k.val + 10 := by rw [h2, h3, five]; ring
  step as ⟨i4, h4⟩
  step as ⟨keys, hkeys, _⟩
  · show i4.val ≤ c.keys.val.length
    omega
  have a1 : AreZ keys.val ((C.keys.drop (10 * k.val)).take 10) := by
    rw [hkeys, List.slice, show i4.val - i1.val = 10 by omega, show i1.val = 10 * k.val by omega]; exact (hc.keys.1.drop _).take _
  have lg : o.digits.val.length = 20 := by rw [← hd.1, ← ho.1, List.length_map]
  refine spec_bind (J.digit_q (d := fun c => p.digits[c]!) _ ⟨⟨by rw [deref_val]; exact lg, fun i hi => ?_⟩, fun c hc => ?_⟩) fun d hdg => ?_
  · simp only [deref_val] at hi ⊢; rw [← ho.1]; simp [hi]
  · have := hd.2 p.digits[c]! (by rw [getElem!_pos p.digits c (by omega)]; exact List.getElem_mem _)
    rw [abs_le]; dsimp only; omega
  refine spec_bind (sums_spec hc keys a1 (by simp; omega) hw _ (deref_z ho.2.2) ok.2.2) fun out hout => ?_
  generalize (C.keys.drop (10 * k.val)).take 10 = K at hout ⊢
  unfold GlazeSamples.Check.Call.sums at hout ⊢
  generalize hf : (fun l => joined C.beta K l + a * dot C.lasting[l]! p.keys.joined) = f at hout ⊢
  refine index_loop _ (fun i (r : alloc.vec.Vec zq.Zq) => AreZ r.val ((List.range 5).map fun l => if l < i then f l - p.digit * v[l]! else f l)) _ _ _ _ (by simp)
    (by simpa using hout) ?_ ?_
  · intro i it it' u hi e t
    have hu : i.val < u.val.length := by rw [t.length]; simp; omega
    have b := t.get hu
    rw [range_at _ (by omega), if_neg (by omega)] at b
    simp only [check.Call.due_loop.body, e, bind_tc_ok, uncurry_apply_pair, secret_deref_mut, vec_mut u i hu, slice_at y i (by omega)]
    refine spec_bind (GlazeLasting.Arith.Laws.mul hdg (hy.get (by omega))) fun m hm => spec_bind (GlazeLasting.Arith.Laws.sub_assign b hm) fun z hz => ?_
    exact (spec_ok _).2 ⟨_, rfl, (set_z t hz i).congr (lane_step (fun l => f l - p.digit * v[l]!) ..)⟩
  · intro it it' u e t
    simp only [check.Call.due_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, t.congr ?_⟩
    rw [five, lane_end]; simp [List.range_succ]
omit [Class.Laws] B in
theorem bytes_size : check.BYTES ⦃ r => r.val = 179 ⦄ := by
  have : glaze_lasting.pairs.TAG.val = 32 := by simp [glaze_lasting.pairs.TAG]
  have := usize_big; have := lanes_val
  unfold check.BYTES; step*

end Refine.GlazeLevers.Check
