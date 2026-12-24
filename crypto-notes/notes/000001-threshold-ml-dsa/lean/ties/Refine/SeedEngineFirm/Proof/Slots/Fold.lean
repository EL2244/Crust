import Refine.SeedEngineFirm.Proof.Slots.Laws
/-! # The fold of one slot at a coin -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {P : Plan} {t : Test}

/-- A state with no group left. -/
theorem joined_side {l} {c : check.Side T} {p : Parts R} (g : c.groups.size.val = upto c.groups.entries.val.length 8)
    (e : c.groups.entries.val = []) (gw : ∀ a ∈ c.groups.weights.val, C.good a) (e1 : c.first.val = []) (e2 : c.others.val = [])
    (hx : Are C.good C.el c.x.val p.xw) (hy : Are C.good C.el c.y.val p.yw) (hz : Is C.good C.el c.z p.z) (xs : p.xs = []) (ys : p.ys = [])
    (l1 : p.xw.length = p.yw.length) (l3 : p.xw.length < 2 ^ 48) : Side C P t l c fun _ => p where
  fine a ha := by
    simp only [List.cons_append, List.mem_cons, List.mem_append, e1, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | (ha | ha) | ha
    exacts [hz.1, hx.1 a ha, hy.1 a ha, gw a ha]
  lengths := by rw [hx.length, hy.length, e]; exact ⟨l1, by simpa using l3, e2⟩
  grouped := ⟨g, by simp [e, cap], by simp [e], by simp [e]⟩
  first := by simp [e1, e]
  main x := ⟨hx.2.symm, hy.2.symm, hz.2.symm, by simp [e1, xs, ys, leftLanes, rightLanes, e]⟩

theorem side_fold (W : Words64) {B : check.Big T} (h : Laws C P B) (ht : TestOk C P t) {s x} (hs : Stands P s x)
    {l c p} (hc : Side C P t l c p) (hl : l < t.blocks.val.length) (hg : GroupsThere P t x l) (x0 : c.x.val ≠ []) (wait : Bool)
    (hw : wait = true ↔ t.split = true ∧ l = 0 ∧ c.groups.entries.val ≠ []) {kept : Slice T} {y} (hk : Are C.good C.el kept.val y)
    (lk : kept.val.length = 2 * blocks t l - 2) {coin z} (hz : Is C.good C.el coin z) (nm : ¬ Meets C.nodes z) :
    check.Side.fold B c P s wait kept coin ⦃ r c' => r = true ∧ c'.x.val ≠ [] ∧ (c.groups.entries.val = [] → c'.x.val.length ≤ c.x.val.length) ∧
      Side C P t (l + 1) c' fun now => (p (if wait then now else x.points)).next C.toChecks (blocks t l) wait y z ⦄ := by
  obtain ⟨b2, b8⟩ := ht.at hl
  have hP := ht.base
  obtain ⟨gz, gx, gy, gf, gw⟩ := hc.goods
  have h0 : t.blocks.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨⟨pack, hpack, epack⟩, p0, p8⟩ := h.pack
  have I := h.whole
  have big := umax W
  obtain ⟨l1, l2, l3⟩ := hc.lengths
  unfold check.Side.fold
  refine spec_bind (Usize.div_spec _ (by simp)) fun i1 e1 => spec_bind (add_ok W i1 1#usize (by simp at e1 ⊢; omega)) fun b eb => ?_
  have eb : b.val = blocks t l := by simp at e1 eb; omega
  rw [← eb] at b2 b8 lk ⊢
  refine spec_bind (I.is_node coin hz.1) fun b1 hb1 => ?_
  rw [hz.2] at hb1
  split
  · next k => exact absurd (hb1.1 k) nm
  next k =>
  refine spec_bind (I.basis b coin (by omega) hz.1) fun near hn => ?_
  refine spec_bind (mul_ok W _ b (by simp; omega)) fun i2 e2 => spec_bind (Usize.sub_spec (by simp at e2 ⊢; omega)) fun i3 e3 => ?_
  have e3 : i3.val = 2 * b.val - 1 := by simp at e2 e3; omega
  refine spec_bind (I.basis i3 coin (by omega) hz.1) fun far hfar => ?_
  rw [hz.2] at hn hfar
  rw [e3] at hfar
  change Are C.good C.el near.val (basisAt C.toChecks b.val z) at hn
  change Are C.good C.el far.val (basisAt C.toChecks (2 * b.val - 1) z) at hfar
  have ln : near.val.length = b.val := by simpa [basisAt] using hn.length
  have lf : far.val.length = 2 * b.val - 1 := by simpa [basisAt] using hfar.length
  refine spec_bind (kept_spec W I hk b (by omega) (by omega) ⟨gz, rfl⟩) fun first hfirst => ?_
  refine spec_bind (vec_at hfar 0#usize (by simp; omega)) fun t0 ht0 => spec_bind (I.times' ht0 hfirst) fun t1 ht1 => ?_
  step as ⟨rest, er⟩
  have hr : Are C.good C.el rest.val ((basisAt C.toChecks (2 * b.val - 1) z).drop 1) := by rw [er]; exact hfar.drop 1
  refine spec_bind (I.dot' hr hk (by rw [er]; simp; omega)) fun t2 ht2 => spec_bind (I.plus' ht1 ht2) fun t3 ht3 => ?_
  have ht3 : Is C.good C.el t3 (nextZ C.toChecks b.val y z (C.el c.z)) := by
    rw [dot_far _ (by omega), basisAt, getD_range_map, if_pos (by simp; omega)] at ht3; exact ht3
  refine spec_bind (I.wipe _) fun _ _ => spec_bind (core.num.Usize.div_ceil_spec _ b (by omega)) fun size es => ?_
  have es : size.val = upto c.x.val.length b.val := by simpa [upto] using es
  have x1 : 0 < c.x.val.length := List.length_pos_iff.2 x0
  have s1 : 0 < size.val := es ▸ upto_pos x1 (by omega)
  have s2 : size.val ≤ c.x.val.length := es ▸ upto_le _ (by omega)
  refine spec_bind (fold_whole_spec W I c.x near.deref size gx (by simpa using hn.1) x0 (by simp; omega) (by simp; omega)
    (by simpa [ln] using es) (by omega)) fun v hv => ?_
  refine spec_bind (fold_whole_spec W I c.y near.deref size gy (by simpa using hn.1) (List.ne_nil_of_length_pos (by omega))
    (by simp; omega) (by simp; omega) (by simpa [ln, ← l1] using es) (by omega)) fun v1 hv1 => ?_
  rw [deref_val, hn.2] at hv hv1
  have far' : ∀ now, (p now).far b.val = size.val := fun now => by rw [Parts.far, (hc.main now).1, List.length_map, es]
  have sz := And.intro hc.grouped.1 hc.grouped.2.1
  have lv := hv.length
  have lv1 := hv1.length
  simp only [blend_length] at lv lv1
  split
  · next k =>
    subst k
    obtain ⟨sp, rfl, k1⟩ := hw.1 rfl
    rcases hc.cases ht with ⟨e, -⟩ | ⟨-, k2, -, k3, w⟩ | ⟨-, -, k, -⟩
    · exact absurd e k1
    swap; · cases k
    have w1 : Waits t 1 := ⟨h0, .inr ⟨rfl, sp⟩⟩
    have b8 : b.val = 8 := eb.trans k3
    have ne : ¬ c.groups.entries.val.isEmpty = true := by simpa using k1
    have v0 : v.val ≠ [] := List.ne_nil_of_length_pos (by omega)
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok, if_neg ne]
    refine (spec_ok _).2 ⟨rfl, v0, fun e => absurd e k1, fun a ha => ?_, ⟨by simp only; omega, by simp only; omega, l3⟩,
      ⟨sz.1, sz.2, fun _ => ⟨w1, v0⟩, hc.grouped.2.2.2⟩, by simp [k1, ln, b8], fun now => ?_⟩
    · simp only [List.cons_append, List.mem_cons, List.mem_append] at ha
      rcases ha with rfl | ((ha | ha) | ha) | ha
      exacts [ht3.1, hv.1 a ha, hv1.1 a ha, hn.1 a ha, gw a ha]
    · obtain ⟨ex, ey, ez, -⟩ := hc.main now
      obtain ⟨e1, -⟩ := hc.parts now
      have n0 : near.val ≠ [] := List.ne_nil_of_length_pos (by omega)
      have := hc.near p0 now b.val
      rw [if_pos k2, b8, ← sz.1, ← b8] at this
      simp only [if_true, next_apart, if_neg n0, far', ex, ey, ez, hv.2, hv1.2, ht3.2, hn.2, this, (e1 k2).1, (e1 k2).2, and_self]
  next k =>
  obtain rfl : wait = false := by simpa using k
  obtain ⟨ex, ey, ez, -⟩ := hc.main x.points
  obtain ⟨e1, e2⟩ := hc.parts x.points
  have near' := hc.near p0 x.points b.val
  simp only [Bool.false_eq_true, if_false, next_joined, far', ex, ey, ez, alloc.vec.Vec.is_empty, bind_tc_ok, hpack]
  split
  · next k =>
    have k1 : c.groups.entries.val = [] := by simpa using k
    have k2 : c.first.val = [] := by rcases hc.cases ht with k | k | k; exacts [k.2, absurd k1 k.1, absurd k1 k.1]
    rw [if_pos k2, k1, List.length_nil, upto_zero (by omega), Nat.mul_zero] at near'
    refine (spec_ok _).2 ⟨rfl, List.ne_nil_of_length_pos (by simp only; omega), fun _ => by simp only; omega,
      joined_side (by rw [sz.1, k1]) k1 gw k2 l3 ?_ ?_ ht3 rfl rfl (by simp) (by simp [near']; omega)⟩
    · simpa [near', blend] using hv
    · simpa [near', blend] using hv1
  next k =>
  have k1 : c.groups.entries.val ≠ [] := by simpa using k
  have w : Waits t l ∧ b.val = 8 := by
    rcases hc.cases ht with k | k | k; exacts [absurd k.1 k1, ⟨k.2.2.2.2, eb.trans k.2.2.2.1⟩, ⟨k.2.2.2.2.1, eb.trans k.2.2.2.1⟩]
  have s3 : c.groups.size.val ≤ c.groups.entries.val.length := sz.1 ▸ upto_le _ (by omega)
  have s4 := Nat.mul_le_mul_left C.pack s3
  refine spec_bind (Pₘ := fun r => r.val = if c.first.val = [] then 1 else b.val) (by cases c.first.val <;> simp) fun b4 e4 => ?_
  have p4 : 0 < b4.val := by rw [e4]; split <;> omega
  refine spec_bind (core.num.Usize.div_ceil_spec _ b4 p4) fun i5 e5 => ?_
  have s5 : i5.val ≤ c.groups.size.val := e5 ▸ upto_le _ p4
  have s6 := Nat.mul_le_mul_left C.pack s5
  refine spec_bind (mul_ok W pack i5 (by rw [epack]; omega)) fun i7 e7 => spec_bind (add_ok W i7 size (by rw [e7, epack]; omega)) fun len _ => ?_
  have s7 : (p x.points).near C.toChecks b.val ≤ C.pack * c.groups.size.val := by
    rw [near']
    refine Nat.mul_le_mul_left _ ?_
    split
    · rw [sz.1, w.2]
    · exact upto_le _ (by omega)
  refine spec_bind (Pₘ := fun r => Are C.good C.el r.1.val (blend (basisAt C.toChecks b.val z) ((p x.points).near C.toChecks b.val) (p x.points).xs) ∧
    Are C.good C.el r.2.val (blend (basisAt C.toChecks b.val z) ((p x.points).near C.toChecks b.val) (p x.points).ys)) ?_ ?_
  · split
    · next k2 =>
      have k2 : c.first.val = [] := by simpa using k2
      refine spec_bind (I.node 1#usize (by simp)) fun one h1 => ?_
      simp only [lift, bind_tc_ok]
      have e1' : (Array.make 1#usize [one]).to_slice.val.map C.el = [1] := by simpa [h.whole.nodes.2] using h1.2
      refine spec_mono (h.fold s x hP hs _ (hc.ready hg k1) near.deref _ _ _ (by simp [ln, w.2]) (by simpa using hn.1)
        (by simpa using h1.1) (.inl e1') rfl rfl) ?_
      rintro ⟨u, u'⟩ hu
      dsimp only at hu ⊢
      rw [e1', show (Array.make 1#usize [one]).to_slice.val.length = 1 by simp, upto_one, blend_one (by simp), blend_one (by simp), deref_val,
        hn.2] at hu
      rwa [near', if_pos k2, (e1 k2).1, (e1 k2).2, w.2, ← sz.1, ← w.2]
    · next k2 =>
      have k2 : c.first.val ≠ [] := by simpa using k2
      have k3 : c.first.val.length = 8 ∧ C.whole = .K := by
        rcases hc.cases ht with k | k | k; exacts [absurd k.1 k1, absurd k.2.1 k2, ⟨k.2.1, k.2.2.2.2.2⟩]
      refine spec_mono (h.fold s x hP hs _ (hc.ready hg k1) c.first.deref near.deref _ _ (by simpa using k3.1) (by simpa using gf)
        (by simpa using hn.1) (.inr ⟨k3.2, by simp [ln, w.2]⟩) rfl rfl) ?_
      rintro ⟨u, u'⟩ hu
      dsimp only at hu ⊢
      rw [deref_val, deref_val, hn.2, ln] at hu
      rwa [near', if_neg k2, (e2 k2).1, (e2 k2).2]
  rintro ⟨u, u'⟩ ⟨hu, hu'⟩
  have := hu.length; have := hu'.length
  simp only [blend_length] at *
  refine spec_bind (extend_spec' _ I.clone u v.deref (by simp; omega)) fun x2 ex2 => ?_
  refine spec_bind (extend_spec' _ I.clone u' v1.deref (by simp; omega)) fun y2 ey2 => ?_
  refine spec_bind (I.wipe_vec _) fun _ _ => spec_bind (I.wipe_vec _) fun _ _ => (spec_ok _).2
    ⟨rfl, List.ne_nil_of_length_pos (by simp [ex2]; omega), fun e => absurd e k1, ?_⟩
  refine joined_side (by simp [upto]) rfl (by simp) rfl l3 ?_ ?_ ht3 rfl rfl (by simp) (by simp; omega)
  · dsimp only; rw [ex2, deref_val]; exact hu.append hv
  · dsimp only; rw [ey2, deref_val]; exact hu'.append hv1

end Refine.SeedEngineFirm.Slots
