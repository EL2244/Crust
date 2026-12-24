import Refine.SeedEngine.Proof.Check.Points
/-! # The fold at a coin, and the tested wires -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Classical
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R}
variable {P : Plan} {f : Folds}

theorem kept_spec (W : Words64) {B : check.Big T} (h : WholeLaws C good el B.WholeInst) {kept : Slice T} {y} (hk : Are good el kept.val y)
    (b : Usize) (h1 : 1 ≤ b.val) (hb : b.val - 1 ≤ kept.val.length) {a z} (ha : Is good el a z) :
    check.Side.fold_loop B { start := 1#usize, «end» := b } kept a ⦃ r => Is good el r (z - ∑ m ∈ Ico 1 b.val, y.getD (m - 1) 0) ⦄ := by
  unfold check.Side.fold_loop
  refine index_loop _ (fun k r => 1 ≤ k ∧ Is good el r (z - ∑ m ∈ Ico 1 k, y.getD (m - 1) 0)) _ _ _ _
    (by simpa using h1) ⟨by simp, by simpa using ha⟩ ?_ ?_
  · rintro m it it' a hm e ⟨k, g⟩
    simp only [check.Side.fold_loop.body, e, bind_tc_ok]
    refine spec_bind (Usize.sub_spec (by simpa using k)) fun i ei => ?_
    have ei : i.val = m.val - 1 := by simpa using ei.1
    refine spec_bind (slice_is hk i (by omega)) fun t ht => spec_bind (h.minus' g ht) fun r hr => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rwa [sum_Ico_succ_top k, ← sub_sub, ← ei]
  · rintro it it' a e g
    simp only [check.Side.fold_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.2⟩
theorem dot_far (b : ℕ) (h : 1 ≤ b) (z : R) (y : List R) : dot ((basisAt C (2 * b - 1) z).drop 1) y =
    ∑ m ∈ Ico 1 (2 * b - 1), lag C.nodes (2 * b - 1) m z * y.getD (m - 1) 0 := by
  rw [dot_getD _ _ (n := 2 * b - 1 - 1) (by simp [basisAt]), sum_Ico_eq_sum_range]
  refine sum_congr rfl fun k hk => ?_
  rw [getD_drop, basisAt, getD_range_map, if_pos (by have := mem_range.1 hk; omega), Nat.add_sub_cancel_left]

/-- A state with no group left. -/
theorem joined_sides {l σ} {c c' : check.Side T} {p : Parts R} (h : Sides C P f good el l c σ) (h0 : f.blocks.val ≠ []) (w : ¬ Waits f (l + 1))
    (g : Grouped C P good c'.groups) (e : c'.groups.entries.val = []) (e1 : c'.first.val = []) (e2 : c'.others = c.others)
    (hx : Are good el c'.x.val p.xw) (hy : Are good el c'.y.val p.yw) (hz : Is good el c'.z p.z) (xs : p.xs = []) (ys : p.ys = [])
    (l1 : p.xw.length = p.yw.length) (l2 : 0 < p.xw.length) (l3 : p.xw.length < 2 ^ 48) :
    Sides C P f good el (l + 1) c' ⟨fun _ => p, σ.others⟩ where
  fine a ha := by
    simp only [List.cons_append, List.mem_cons, List.mem_append, e1, e2, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | (ha | ha) | ha
    exacts [hz.1, hx.1 a ha, hy.1 a ha, h.goods.2.2.2.1 a ha]
  lengths := by rw [hx.length, hy.length, e]; exact ⟨l1, by simpa using l3⟩
  grouped := ⟨g, by simp [e, w], by simp [e]⟩
  first := by simp [e1, w]
  others := e2 ▸ h.others
  main x := by
    dsimp only
    rw [if_neg h0]
    refine ⟨List.ne_nil_of_length_pos (hx.length ▸ l2), hx.2.symm, hy.2.symm, hz.2.symm, ?_⟩
    simp [e1, xs, ys, leftLanes, rightLanes, e]

theorem fold_spec (W : Words64) {B : check.Big T} (h : LevelLaws C good el B) (hP : All.Base P) (hf : All.Blocks C P f) {s x} (hs : Stands P s x)
    {l c σ} (hc : Sides C P f good el l c σ) (hl : l < f.blocks.val.length) (hg : GroupsThere P f x l) (wait : Bool)
    (hw : wait = (f.split && l == 0)) {kept : Slice T} {y} (hk : Are good el kept.val y) (lk : kept.val.length = 2 * blocks f l - 2)
    {coin z} (hz : Is good el coin z) : check.Side.fold B c P s wait kept coin ⦃ r c' => if Meets C.nodes z then r = false ∧ c' = c else
      r = true ∧ Sides C P f good el (l + 1) c' ⟨fun now => (σ.main (if wait then now else x.points)).next C (blocks f l) wait y z, σ.others⟩ ⦄ := by
  obtain ⟨b2, b8⟩ := hf.at hl
  obtain ⟨gz, gx, gy, go, gf⟩ := hc.goods
  have h0 : f.blocks.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨⟨pack, hpack, epack⟩, p0, p8, -⟩ := h.pack
  have I := h.whole
  have big := umax W
  obtain ⟨l1, l2⟩ := hc.lengths
  unfold check.Side.fold
  refine spec_bind (Usize.div_spec _ (by simp)) fun i1 e1 => spec_bind (add_ok W i1 1#usize (by simp at e1 ⊢; omega)) fun b eb => ?_
  have eb : b.val = blocks f l := by simp at e1 eb; omega
  rw [← eb] at b2 b8 lk ⊢
  refine spec_bind (I.is_node coin hz.1) fun b1 hb1 => ?_
  rw [hz.2] at hb1
  split
  · next k => exact (spec_ok _).2 (by simp [hb1.1 k])
  next k =>
  have nm : ¬ Meets C.nodes z := fun m => k (hb1.2 m)
  simp only [if_neg nm]
  refine spec_bind (I.basis b coin (by omega) hz.1) fun near hn => ?_
  refine spec_bind (mul_ok W _ b (by simp; omega)) fun i2 e2 => spec_bind (Usize.sub_spec (by simp at e2 ⊢; omega)) fun i3 e3 => ?_
  have e3 : i3.val = 2 * b.val - 1 := by simp at e2 e3; omega
  refine spec_bind (I.basis i3 coin (by omega) hz.1) fun far hfar => ?_
  rw [hz.2] at hn hfar
  rw [e3] at hfar
  change Are good el near.val (basisAt C b.val z) at hn
  change Are good el far.val (basisAt C (2 * b.val - 1) z) at hfar
  have ln : near.val.length = b.val := by simpa [basisAt] using hn.length
  have lf : far.val.length = 2 * b.val - 1 := by simpa [basisAt] using hfar.length
  refine spec_bind (kept_spec W I hk b (by omega) (by omega) ⟨gz, rfl⟩) fun first hfirst => ?_
  refine spec_bind (vec_at hfar 0#usize (by simp; omega)) fun t ht => spec_bind (I.times' ht hfirst) fun t1 ht1 => ?_
  step as ⟨rest, er⟩
  have hr : Are good el rest.val ((basisAt C (2 * b.val - 1) z).drop 1) := by rw [er]; exact hfar.drop 1
  refine spec_bind (I.dot' hr hk (by rw [er]; simp; omega)) fun t2 ht2 => spec_bind (I.plus' ht1 ht2) fun t3 ht3 => ?_
  have ht3 : Is good el t3 (nextZ C b.val y z (el c.z)) := by
    rw [dot_far _ (by omega), basisAt, getD_range_map, if_pos (by simp; omega)] at ht3; exact ht3
  refine spec_bind (I.wipe _) fun _ _ => spec_bind (core.num.Usize.div_ceil_spec _ b (by omega)) fun size es => ?_
  have es : size.val = upto c.x.val.length b.val := by simpa [upto] using es
  have x0 := (hc.folded h0 x.points).1
  have x1 : 0 < c.x.val.length := List.length_pos_iff.2 x0
  have s1 : 0 < size.val := es ▸ upto_pos x1 (by omega)
  have s2 : size.val ≤ c.x.val.length := es ▸ upto_le _ (by omega)
  refine spec_bind (fold_whole_spec W I c.x near.deref size gx (by simpa using hn.1) x0 (by simp; omega) (by simp; omega)
    (by simpa [ln] using es) (by omega)) fun v hv => ?_
  refine spec_bind (fold_whole_spec W I c.y near.deref size gy (by simpa using hn.1) (List.ne_nil_of_length_pos (by omega))
    (by simp; omega) (by simp; omega) (by simpa [ln, ← l1] using es) (by omega)) fun v1 hv1 => ?_
  rw [deref_val, hn.2] at hv hv1
  have far' : ∀ now, (σ.main now).far b.val = size.val := fun now => by rw [Parts.far, (hc.folded h0 now).2.1, List.length_map, es]
  have sz := hc.grouped.1.size
  split
  · next k =>
    subst k
    have ⟨sp, l0⟩ : f.split = true ∧ l = 0 := by simpa using hw.symm
    subst l0
    rcases hc.cases hf hl with ⟨-, -, k⟩ | ⟨k1, k2, -, k3, w⟩ | ⟨-, -, k, -⟩
    · rw [k] at hw; cases hw
    swap; · cases k
    have w1 : Waits f 1 := ⟨h0, .inr ⟨rfl, sp⟩⟩
    have b8 : b.val = 8 := eb.trans k3
    have ne : ¬ c.groups.entries.val.isEmpty = true := by simpa using k1
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok, if_neg ne]
    refine (spec_ok _).2 ⟨rfl, fun a ha => ?_, ?_, ?_, ?_, hc.others, fun now => ?_⟩
    · simp only [List.cons_append, List.mem_cons, List.mem_append] at ha
      rcases ha with rfl | ((ha | ha) | ha) | ha
      exacts [ht3.1, hv.1 a ha, hv1.1 a ha, go a ha, hn.1 a ha]
    · have := hv.length; have := hv1.length
      simp only [blend_length] at *; omega
    · have := hc.grouped
      rw [if_pos w] at this
      rwa [if_pos w1]
    · simp [w1, ln, b8]
    · obtain ⟨-, ex, ey, ez, e1, -⟩ := hc.folded h0 now
      have n0 : near.val ≠ [] := List.ne_nil_of_length_pos (by omega)
      have := hc.near h0 p0 now b.val
      rw [if_pos k2, b8, ← sz.1, ← b8] at this
      simp only [if_true, if_neg h0, next_apart, if_neg n0, far', ex, ey, ez, hv.2, hv1.2, ht3.2, hn.2, this, (e1 k2).1, (e1 k2).2, and_self,
        and_true]
      exact List.ne_nil_of_length_pos (by rw [hv.length, blend_length]; omega)
  next k =>
  obtain rfl : wait = false := by simpa using k
  have w1 : ¬ Waits f (l + 1) := fun w => by
    rcases w.2 with e | ⟨e, sp⟩
    · omega
    · obtain rfl : l = 0 := by omega
      simp [sp] at hw
  obtain ⟨-, ex, ey, ez, e1, e2⟩ := hc.folded h0 x.points
  have near' := hc.near h0 p0 x.points b.val
  simp only [Bool.false_eq_true, if_false, next_joined, far', ex, ey, ez, alloc.vec.Vec.is_empty, bind_tc_ok, hpack]
  split
  · next k =>
    have k1 : c.groups.entries.val = [] := by simpa using k
    have k2 : c.first.val = [] := by rcases hc.cases hf hl with k | k | k; exacts [k.2.1, absurd k1 k.1, absurd k1 k.1]
    rw [if_pos k2, k1, List.length_nil, upto_zero (by omega), Nat.mul_zero] at near'
    refine (spec_ok _).2 ⟨rfl, joined_sides hc h0 w1 hc.grouped.1 k1 k2 rfl ?_ ?_ ht3 rfl rfl (by simp) (by simp; omega) (by simp [near']; omega)⟩
    · simpa [near', blend] using hv
    · simpa [near', blend] using hv1
  next k =>
  have k1 : c.groups.entries.val ≠ [] := by simpa using k
  have w : Waits f l ∧ b.val = 8 := by
    rcases hc.cases hf hl with k | k | k; exacts [absurd k.1 k1, ⟨k.2.2.2.2, eb.trans k.2.2.2.1⟩, ⟨k.2.2.2.2.1, eb.trans k.2.2.2.1⟩]
  have s3 : c.groups.size.val ≤ c.groups.entries.val.length := sz.1 ▸ upto_le _ (by omega)
  have s4 := Nat.mul_le_mul_left C.pack s3
  refine spec_bind (Pₘ := fun r => r.val = if c.first.val = [] then 1 else b.val) (by cases c.first.val <;> simp) fun b4 e4 => ?_
  have p4 : 0 < b4.val := by rw [e4]; split <;> omega
  refine spec_bind (core.num.Usize.div_ceil_spec _ b4 p4) fun i5 e5 => ?_
  have s5 : i5.val ≤ c.groups.size.val := e5 ▸ upto_le _ p4
  have s6 := Nat.mul_le_mul_left C.pack s5
  refine spec_bind (mul_ok W pack i5 (by rw [epack]; omega)) fun i7 e7 => spec_bind (add_ok W i7 size (by rw [e7, epack]; omega)) fun len _ => ?_
  have s7 : (σ.main x.points).near C b.val ≤ C.pack * c.groups.size.val := by
    rw [near']
    refine Nat.mul_le_mul_left _ ?_
    split
    · rw [sz.1, w.2]
    · exact upto_le _ (by omega)
  refine spec_bind (Pₘ := fun r => Are good el r.1.val (blend (basisAt C b.val z) ((σ.main x.points).near C b.val) (σ.main x.points).xs) ∧
    Are good el r.2.val (blend (basisAt C b.val z) ((σ.main x.points).near C b.val) (σ.main x.points).ys)) ?_ ?_
  · split
    · next k2 =>
      have k2 : c.first.val = [] := by simpa using k2
      refine spec_bind (I.node 1#usize (by simp)) fun one h1 => ?_
      simp only [lift, bind_tc_ok]
      have e1' : (Array.make 1#usize [one]).to_slice.val.map el = [1] := by simpa [h.whole.nodes.2] using h1.2
      refine spec_mono (h.fold P s x hP hs _ (hc.ready hg w.1 k1) near.deref _ _ _ (by simp [ln, w.2]) (by simpa using hn.1)
        (by simpa using h1.1) (.inl e1') rfl rfl) ?_
      rintro ⟨u, u'⟩ hu
      dsimp only at hu ⊢
      rw [e1', show (Array.make 1#usize [one]).to_slice.val.length = 1 by simp, upto_one, blend_one (by simp), blend_one (by simp), deref_val,
        hn.2] at hu
      rwa [near', if_pos k2, (e1 k2).1, (e1 k2).2, w.2, ← sz.1, ← w.2]
    · next k2 =>
      have k2 : c.first.val ≠ [] := by simpa using k2
      have k3 : c.first.val.length = 8 ∧ C.whole = .K := by
        rcases hc.cases hf hl with k | k | k; exacts [absurd k.1 k1, absurd k.2.1 k2, ⟨k.2.1, k.2.2.2.2.2⟩]
      refine spec_mono (h.fold P s x hP hs _ (hc.ready hg w.1 k1) c.first.deref near.deref _ _ (by simpa using k3.1) (by simpa using gf)
        (by simpa using hn.1) (.inr ⟨k3.2, by simp [ln, w.2]⟩) rfl rfl) ?_
      rintro ⟨u, u'⟩ hu
      dsimp only at hu ⊢
      rw [deref_val, deref_val, hn.2, ln] at hu
      rwa [near', if_neg k2, (e2 k2).1, (e2 k2).2]
  rintro ⟨u, u'⟩ ⟨hu, hu'⟩
  have := hu.length; have := hu'.length; have := hv.length; have := hv1.length
  simp only [blend_length] at *
  refine spec_bind (extend_spec' _ I.clone u v.deref (by simp; omega)) fun x2 ex2 => ?_
  refine spec_bind (extend_spec' _ I.clone u' v1.deref (by simp; omega)) fun y2 ey2 => ?_
  refine spec_bind (I.wipe_vec _) fun _ _ => spec_bind (I.wipe_vec _) fun _ _ => (spec_ok _).2 ⟨rfl, ?_⟩
  refine joined_sides hc h0 w1 ⟨by simp, by simp [upto, cap], by simp⟩ rfl rfl rfl ?_ ?_ ht3 rfl rfl (by simp) (by simp; omega) (by simp; omega)
  · dsimp only; rw [ex2, deref_val]; exact hu.append hv
  · dsimp only; rw [ey2, deref_val]; exact hu'.append hv1

end Refine.SeedEngine.Batch.Check.Proof
