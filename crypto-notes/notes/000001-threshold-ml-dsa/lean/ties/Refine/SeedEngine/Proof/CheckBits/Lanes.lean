import Refine.SeedEngine.Proof.CheckBits.Defs
import Refine.SeedEngine.Proof.Plan.Vecs
/-! # Groups of lanes and their products -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan} {s : store.Store} {x : Mem}

theorem _root_.Refine.SeedEngine.Batch.Check.All.Base.degree (h : Check.All.Base P) : Degree (deg P) := (degree_of h.terms).1
theorem _root_.Refine.SeedEngine.Batch.Check.All.Base.deg_bounds (h : Check.All.Base P) : 2 ≤ deg P ∧ deg P ≤ 8 :=
  ⟨h.degree.bounds.1, h.degree.bounds.2.1⟩
theorem words_cells (W : Words64) (v : Slice U64) (a w g : Usize) (h : a.val + w.val ≤ v.val.length) (hg : 4 * g.val ≤ w.val)
    (hw : w.val < 2 ^ 32) : check.bits.words v a w g ⦃ r => ∀ t < 4, r.val[t]! =
      if 4 * g.val + t < w.val then v.val[a.val + 4 * g.val + t]! else 0#u64 ⦄ := by
  have hm := umax W
  have hv := v.property
  unfold check.bits.words
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  split
  · rename_i c
    have c : i1.val ≤ w.val := c
    step as ⟨z, back, hz, hb⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨u, hu, lu⟩
    have lu : u.val.length = 4 := by have : u.val.length = i6.val - i3.val := lu; omega
    step with core.slice.Slice.copy_from_slice.step_spec _ z u (by simp [hz, lu]) as ⟨y, hy⟩
    intro t ht
    rw [hb, hy, Array.from_slice_val _ _ (by simpa using lu), hu, List.getElem!_slice _ _ _ _ (by omega), if_pos (by omega)]
    congr 1; omega
  · rename_i c
    have c : ¬ i1.val ≤ w.val := c
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨z, back, hz, lz, hb⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨u, hu, lu⟩
    have lu : u.val.length = i3.val := by have : u.val.length = i6.val - i5.val := lu; omega
    step with core.slice.Slice.copy_from_slice.step_spec _ z u (lz.trans lu.symm) as ⟨y, hy⟩
    intro t ht
    rw [hb, hy]
    split
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), hu, List.getElem!_slice _ _ _ _ (by omega)]
      congr 1; omega
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
      exact UScalar.eq_of_val_eq (word_zero t)
theorem words_spec (W : Words64) (v : Slice U64) (a w g : Usize) (h : a.val + w.val ≤ v.val.length) (hg : 4 * g.val ≤ w.val)
    (hw : w.val < 2 ^ 32) : check.bits.words v a w g ⦃ r => ∀ i < 256, B r i =
      if 256 * g.val + i < 64 * w.val then bitK (bit v.val (64 * a.val + (256 * g.val + i))) else 0 ⦄ := by
  refine spec_mono (words_cells W v a w g h hg hw) fun r hr i hi => ?_
  rw [B_eq, kb, hr _ (by omega), bit_eq, show (64 * a.val + (256 * g.val + i)) / 64 = a.val + 4 * g.val + i / 64 by omega,
    show (64 * a.val + (256 * g.val + i)) % 64 = i % 64 by omega]
  by_cases c : 4 * g.val + i / 64 < w.val
  · rw [if_pos c, if_pos (by omega)]; rfl
  · rw [if_neg c, if_neg (by omega)]; simp

theorem planes_spec (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) (M : Usize) (hM : M.val = deg P) (w : Wire) (g : Usize)
    (h : Has P x w.val g.val) :
    check.bits.planes M s w g ⦃ r => ∀ i < 256, pt M.val r.val 0 i = (x.points w.val).ks.getD (256 * g.val + i) 0 ⦄ := by
  obtain ⟨hw, hr, hg, ht⟩ := h
  have hb := hP.deg_bounds
  have hc : (node P w.val).count.val < 2 ^ 32 := hP.nodes _ hw
  have hm := umax W
  unfold check.bits.planes
  refine spec_bind (point_is hs w hw) fun d hd => ?_
  refine spec_bind (Batch.Proof.words_spec d) fun v hv => ?_
  have hp := (hr ▸ hd).wordsOf ht
  rw [← hv, ← hM] at hp
  generalize (node P w.val).count.val = count at *
  generalize (x.points w.val).ks = y at *
  have hl := hp.words
  step as ⟨n, hn⟩
  have hn : n.val = (count + 63) / 64 := by
    rw [hn]; show v.val.length / M.val = _
    rw [hl, Nat.mul_div_cancel_left _ (by omega)]
  unfold check.bits.planes_loop
  refine spec_mono (fill_loop _ (fun c r => ∀ i < 256, B r i = if 256 * g.val + i < 64 * n.val then
    bitK (bit v.val (64 * (c * n.val) + (256 * g.val + i))) else 0) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro c it it' z _ hc e _ _
    have h1 : (c.val + 1) * n.val ≤ M.val * n.val := Nat.mul_le_mul_right _ hc
    have h2 : (c.val + 1) * n.val = c.val * n.val + n.val := by ring
    have h3 := v.property
    rw [← hn] at hl
    simp only [check.bits.planes_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step with words_spec W v a n g (by omega) (by omega) (by omega) as ⟨u, hu⟩
    step as ⟨z', hz⟩
    exact ⟨u, ha ▸ hu, by rw [hz]⟩
  · intro it it' z e
    simp [check.bits.planes_loop.body, e]
  · rintro r ⟨hr, -⟩ i hi
    have e : pt M.val r.val 0 i = ∑ c ∈ range M.val, (if 256 * g.val + i < 64 * n.val then
        bitK (bit v.val (64 * (c * n.val) + (256 * g.val + i))) else 0) * zeta M.val ^ c :=
      sum_congr rfl fun c hc => by rw [zero_add, hr c (Nat.zero_le _) (by simpa using hc) i hi]
    rw [e]
    by_cases c : 256 * g.val + i < 64 * n.val
    · simp only [if_pos c]
      rw [← hp.lane_getD (hn ▸ c), ← hn]; rfl
    · simp only [if_neg c, zero_mul, sum_const_zero]
      rw [List.getD_eq_default _ _ (by rw [hp.length]; omega)]
/-- A group of a public vector of bits. -/
theorem shown_spec (W : Words64) {m count : ℕ} {v : Slice U64} {y : List K} (h : Planes m 1 count v.val y) (hc : count < 2 ^ 32)
    (g : Usize) (hg : 256 * g.val < count) : check.bits.words v 0#usize v.len g ⦃ r => ∀ i < 256, B r i = y.getD (256 * g.val + i) 0 ⦄ := by
  have hl : v.len.val = (count + 63) / 64 := by simpa using h.words
  have hl' : v.val.length = v.len.val := by simp
  refine spec_mono (words_spec W v 0#usize v.len g (by simp) (by omega) (by omega)) fun r hr i hi => ?_
  rw [hr i hi, show 64 * (0#usize : Usize).val + (256 * g.val + i) = 256 * g.val + i by simp]
  by_cases c : 256 * g.val + i < count
  · rw [if_pos (by omega), h.bits, List.getD_eq_getElem _ _ (by simpa using c)]; simp
  · rw [List.getD_eq_default _ _ (by rw [h.length]; omega)]
    split
    · have := h.2.1 0 (by omega) (256 * g.val + i) (by omega) (by omega)
      rw [show 64 * (0 * ((count + 63) / 64)) + (256 * g.val + i) = 256 * g.val + i by omega] at this
      rw [this, bitK_false]
    · rfl

/-- The first n planes as a polynomial in z, in lane i. -/
def low (z : K) (p : Array k.K 15#usize) (n i : ℕ) : K := ∑ j ∈ range n, B p.val[j]! i * z ^ j
theorem low_set (z : K) (p : Array k.K 15#usize) (j : Usize) (hj : j.val < 15) {n : ℕ} (hn : j.val < n) (v : k.K) (i : ℕ) {d : K}
    (h : B v i = B p.val[j.val]! i + d) : low z (p.set j v) n i = low z p n i + d * z ^ j.val := by
  have e : ∀ t ∈ range n, B (p.set j v).val[t]! i * z ^ t = B p.val[t]! i * z ^ t + if t = j.val then d * z ^ j.val else 0 := by
    intro t _
    rw [Gaps.get_array _ _ (by simpa using hj)]
    split
    · subst t; rw [h, add_mul]
    · rw [add_zero]
  rw [low, low, sum_congr rfl e, sum_add_distrib, sum_ite_eq', if_pos (by simpa using hn)]
theorem zeta_low {m : ℕ} (h : Degree m) : zeta m ^ m = 1 + zeta m + if m = 8 then zeta m ^ 3 + zeta m ^ 4 else 0 := by
  rw [zeta_root h, inE, lowTerms]
  split
  · rw [digits_eq _ (w := 5) (by norm_num)]; simp [sum_range_succ, Nat.testBit]; ring
  · rw [digits_eq _ (w := 2) (by norm_num)]; simp [sum_range_succ, Nat.testBit]

theorem product_row {M : Usize} (h8 : M.val ≤ 8) (z : K) (a b : Array k.K M) (p : Array k.K 15#usize) (t : Usize) (ht : t.val < M.val) :
    check.bits.product_loop0_loop0 ⟨0#usize, M⟩ a b p t ⦃ r => ∀ i, low z r (2 * M.val - 1) i =
      low z p (2 * M.val - 1) i + B a.val[t.val]! i * z ^ t.val * ∑ c ∈ range M.val, B b.val[c]! i * z ^ c ⦄ := by
  unfold check.bits.product_loop0_loop0
  refine index_loop _ (fun n r => ∀ i, low z r (2 * M.val - 1) i =
      low z p (2 * M.val - 1) i + B a.val[t.val]! i * z ^ t.val * ∑ c ∈ range n, B b.val[c]! i * z ^ c) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro c it it' r hc e I
    simp only [check.bits.product_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step with Gaps.read_array as ⟨k1, h1⟩
    step with Gaps.read_array as ⟨k2, h2⟩
    step with Gaps.read_array as ⟨k3, h3⟩
    step with and_B as ⟨k4, h4⟩
    step with plus_B as ⟨k5, h5⟩
    step as ⟨j', hj'⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, fun i => ?_⟩
    rw [hr, low_set z r j' (by omega) (by omega) k5 i (d := B k4 i) (by rw [h5, h1, hj, hj']), I, h4, h2, h3, sum_range_succ, hj', pow_add]
    ring
  · intro it it' r e I
    simp only [check.bits.product_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
theorem product_rows {M : Usize} (h8 : M.val ≤ 8) (z : K) (a b : Array k.K M) :
    check.bits.product_loop0 ⟨0#usize, M⟩ a b (Array.repeat 15#usize k.K.ZERO) ⦃ r => ∀ i, low z r (2 * M.val - 1) i =
      (∑ c ∈ range M.val, B a.val[c]! i * z ^ c) * ∑ c ∈ range M.val, B b.val[c]! i * z ^ c ⦄ := by
  unfold check.bits.product_loop0
  refine index_loop _ (fun n r => ∀ i, low z r (2 * M.val - 1) i =
      (∑ c ∈ range n, B a.val[c]! i * z ^ c) * ∑ c ∈ range M.val, B b.val[c]! i * z ^ c) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro i
    rw [low, sum_eq_zero fun j hj => ?_]
    · simp
    · have : j < 15 := by have := mem_range.1 hj; omega
      rw [Array.repeat_val, getElem!_pos _ _ (by simpa using this), List.getElem_replicate, B_zero, zero_mul]
  · intro c it it' r hc e I
    simp only [check.bits.product_loop0.body, e, bind_tc_ok]
    step with product_row h8 z a b r c hc as ⟨r', hr⟩
    exact ⟨_, rfl, fun i => by rw [hr, I, sum_range_succ, add_mul]⟩
  · intro it it' r e I
    simp only [check.bits.product_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
theorem product_down {M : Usize} (hM : Degree M.val) (n : Usize) (hn : n.val = M.val - 1) (p : Array k.K 15#usize) :
    check.bits.product_loop1 M ⟨0#usize, n⟩ p ⦃ r => ∀ i, low (zeta M.val) r M.val i = low (zeta M.val) p (2 * M.val - 1) i ⦄ := by
  obtain ⟨h2, h8, -⟩ := hM.bounds
  unfold check.bits.product_loop1
  refine index_loop _ (fun t r => ∀ i, low (zeta M.val) r (2 * M.val - 1 - t) i = low (zeta M.val) p (2 * M.val - 1) i)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro t it it' r ht e I
    simp only [check.bits.product_loop1.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨j, ej⟩
    step as ⟨i3, e3⟩
    step with Gaps.read_array as ⟨k2, f2⟩
    step with Gaps.read_array as ⟨k3, f3⟩
    step with plus_B as ⟨k4, f4⟩
    step as ⟨i4, e4⟩
    step as ⟨p1, g1⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step with Gaps.read_array as ⟨k5, f5⟩
    step with Gaps.read_array as ⟨k6, f6⟩
    step with plus_B as ⟨k7, f7⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨_, back, _, hb⟩
    have top : ∀ i, low (zeta M.val) r (2 * M.val - 1 - t.val) i = low (zeta M.val) r j.val i +
        B k3 i * (zeta M.val ^ i4.val * zeta M.val ^ M.val) := fun i => by
      rw [show 2 * M.val - 1 - t.val = j.val + 1 by omega, low, sum_range_succ, ← pow_add, show i4.val + M.val = j.val by omega, f3]; rfl
    have q6 : k6 = k3 := by rw [f6, g1, Gaps.get_array _ _ (by simp; omega), if_neg (by omega), f3]
    have two : ∀ i, low (zeta M.val) (back k7) j.val i = low (zeta M.val) r j.val i + B k3 i * zeta M.val ^ i4.val +
        B k3 i * zeta M.val ^ (i4.val + 1) := fun i => by
      rw [hb, low_set _ p1 i8 (by omega) (by omega) k7 i (d := B k3 i) (by rw [f7, f5, q6, show i6.val = i8.val by omega]), g1,
        low_set _ r i4 (by omega) (by omega) k4 i (d := B k3 i) (by rw [f4, f2, show i3.val = i4.val by omega]),
        show i8.val = i4.val + 1 by omega]
    have keep : (back k7).val[j.val]! = k3 := by rw [hb, Gaps.get_array _ _ (by simp; omega), if_neg (by omega), ← f6, q6]
    have hz := zeta_low hM
    simp only [show 2 * M.val - 1 - (t.val + 1) = j.val by omega]
    split
    · rename_i c
      have c : M.val = 8 := by rw [c]; rfl
      step as ⟨i9, e9⟩
      step with Gaps.read_array as ⟨k8, f8⟩
      step with Gaps.read_array as ⟨k9, f9⟩
      step with plus_B as ⟨k10, f10⟩
      step as ⟨i10, e10⟩
      step as ⟨p3, g3⟩
      step as ⟨i11, e11⟩
      step with Gaps.read_array as ⟨k11, f11⟩
      step with Gaps.read_array as ⟨k12, f12⟩
      step with plus_B as ⟨k13, f13⟩
      step as ⟨i12, e12⟩
      step as ⟨p4, g4⟩
      refine ⟨_, rfl, fun i => ?_⟩
      have q12 : k12 = k3 := by rw [f12, g3, Gaps.get_array _ _ (by simp; omega), if_neg (by omega), keep]
      rw [g4, low_set _ p3 i12 (by omega) (by omega) k13 i (d := B k3 i) (by rw [f13, f11, q12, show i11.val = i12.val by omega]), g3,
        low_set _ (back k7) i10 (by omega) (by omega) k10 i (d := B k3 i) (by rw [f10, f8, f9, keep, show i9.val = i10.val by omega]),
        two, ← I, top, hz, if_pos c, show i10.val = i4.val + 3 by omega, show i12.val = i4.val + 4 by omega]
      ring
    · rename_i c
      have c : ¬ M.val = 8 := fun q => c (UScalar.eq_of_val_eq q)
      refine (spec_ok _).2 ⟨_, rfl, fun i => ?_⟩
      rw [two, ← I, top, hz, if_neg c]
      ring
  · intro it it' r e I
    simp only [check.bits.product_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun i => by rw [← I i, show 2 * M.val - 1 - n.val = M.val by omega]⟩
theorem product_spec {M : Usize} (hM : Degree M.val) (a b : Array k.K M) :
    check.bits.product a b ⦃ r => ∀ i, pt M.val r.val 0 i = pt M.val a.val 0 i * pt M.val b.val 0 i ⦄ := by
  obtain ⟨h2, h8, -⟩ := hM.bounds
  unfold check.bits.product
  refine spec_bind (product_rows h8 (zeta M.val) a b) fun p hp => ?_
  step as ⟨n, hn⟩
  refine spec_bind (product_down hM n hn p) fun p2 h => ?_
  step as ⟨z, back, hz, hb⟩
  step as ⟨u, hu, lu⟩
  have lu : u.val.length = M.val := lu
  step with core.slice.Slice.copy_from_slice.step_spec _ z u (by simp [hz, lu]) as ⟨y, hy⟩
  intro i
  simp only [pt, zero_add]
  rw [← hp, ← h, hb, hy, Array.from_slice_val _ _ lu, hu, low]
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.1 hc
  rw [List.getElem!_slice _ _ _ _ (by simp; omega), zero_add, Array.val_to_slice]

theorem block_spec (M : Usize) (v : Slice k.K) (m : Usize) (h0 : 0 < M.val) (h : M.val * (m.val + 1) ≤ v.val.length) :
    check.bits.block M v m ⦃ r => ∀ c < M.val, r.val[c]! = v.val[M.val * m.val + c]! ⦄ := by
  have hv := v.property
  have e : M.val * (m.val + 1) = M.val * m.val + M.val := by ring
  have e' : m.val + 1 ≤ M.val * (m.val + 1) := Nat.le_mul_of_pos_left _ h0
  unfold check.bits.block
  step as ⟨z, back, hz, hb⟩
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  rw [h1] at h2
  step as ⟨u, hu, lu⟩
  have lu : u.val.length = M.val := by have : u.val.length = i2.val - i.val := lu; omega
  step with core.slice.Slice.copy_from_slice.step_spec _ z u (by simp [hz, lu]) as ⟨y, hy⟩
  intro c hc
  rw [hb, hy, Array.from_slice_val _ _ lu, hu, List.getElem!_slice _ _ _ _ (by omega), hi]
theorem powers_spec (_W : Words64) (hP : Check.All.Base P) (M : Usize) (hM : M.val = deg P) :
    check.bits.powers M P ⦃ r => ∀ c < M.val, elK r.val[c]! = zeta M.val ^ c ⦄ := by
  have hb := hP.deg_bounds
  unfold check.bits.powers
  step as ⟨z, back, hz, hb⟩
  refine spec_bind (small_spec P.terms hP.terms) fun e he => ?_
  refine spec_bind (Refine.SeedEngine.Proof.powers_spec e he) fun a ha => ?_
  step as ⟨u, hu, lu⟩
  have lu : u.val.length = M.val := lu
  step with core.slice.Slice.copy_from_slice.step_spec _ z u (by simp [hz, lu]) as ⟨y, hy⟩
  intro c hc
  rw [hb, hy, Array.from_slice_val _ _ lu, hu, List.getElem!_slice _ _ _ _ (by simp; omega), zero_add, Array.val_to_slice, power_at ha (by omega), hM]
  exact if_pos (show c < deg P by omega)

end Refine.SeedEngine.Batch.Proof.Bits
