import Refine.LargeEngine.Proof.Poly.Room
/-! # The small calls of check/ring.rs on entries of eight lanes -/
noncomputable section
namespace Refine.LargeEngine.Power
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Polys
open Refine.LargeEngine.Poly
open poly.eight (Lanes)
variable {W R : Type} [CommRing R] {I : poly.Word W} {φ : W → R}

/-- The coordinates of z times the point with the coordinates f. -/
def dbl {S : Type} [Ring S] (f : ℕ → S) (d : ℕ) : S := (if d = 0 then 0 else f (d - 1)) - if d = 0 ∨ d = 1 ∨ d = 3 ∨ d = 4 then f 7 else 0
theorem cell_repeat (a : W) {l : ℕ} (hl : l < 8) : cell φ l (Array.repeat 8#usize a) = φ a := by
  rw [cell, Array.repeat_val, rd_replicate', if_pos (by simpa using hl)]
theorem cell_set (a : Lanes W) (c : Usize) (hc : c.val < 8) (v : W) (l : ℕ) : cell φ l (a.set c v) = if l = c.val then φ v else cell φ l a := by
  rw [cell, Array.set_val_eq, rd_set, len_array]
  exact if_congr (and_iff_left hc) rfl rfl
theorem get_vec (φ : W → R) (a : alloc.vec.Vec W) (i : Usize) (h : i.val < a.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice W) a i ⦃ r => φ r = rd φ a.val i.val ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (alloc.vec.Vec.index_usize_spec a i h) fun _ e => e ▸ rd_get _
theorem get_lanes (φ : W → R) (a : Slice (Lanes W)) (i : Usize) (h : i.val < a.val.length) :
    Slice.index_usize a i ⦃ r => ∀ l, cell φ l r = rd (cell φ l) a.val i.val ⦄ :=
  spec_mono (Slice.index_usize_spec a i h) fun _ e _ => e ▸ rd_get _

theorem copies_spec (t : Array (Lanes W) 256#usize) (a : Array W 256#usize) :
    check.ring.copies I t a ⦃ r => ∀ l < 8, ∀ i < 256, rd (cell φ l) r.val i = rd φ a.val i ⦄ := by
  refine spec_all (by norm_num) fun l hl => ?_
  unfold check.ring.copies check.ring.copies_loop
  refine spec_mono (put_loop (cell φ l) (·.val) _ 0 (rd φ a.val) _ _ _ (by simp) (by rw [len_array, Nat.zero_add]) ?_ ?_) fun r h i hi => ?_
  · intro i it it' s _ hi e _ h
    simp only [check.ring.copies_loop.body, e, bind_tc_ok]
    step with get_array φ as ⟨u, hu⟩
    step as ⟨y, hy⟩
    exact ⟨_, Array.repeat 8#usize u, rfl, by simp [hy], by rw [cell_repeat _ hl, hu]⟩
  · intro it it' t e
    simp [check.ring.copies_loop.body, e]
  · rw [h.2, if_pos (by simpa using hi), Nat.sub_zero]
theorem lay_spec (t : Slice (Lanes W)) (c : Usize) (v : Slice W) (first step : Usize) (hc : c.val < 8) (hs : 1 ≤ step.val)
    (h : first.val + step.val * v.val.length < t.val.length + step.val) :
    check.ring.lay I t c v first step ⦃ r => r.val.length = t.val.length ∧ ∀ l j, rd (cell φ l) r.val j =
      if l = c.val ∧ first.val ≤ j ∧ step.val ∣ j - first.val ∧ (j - first.val) / step.val < v.val.length then
        rd φ v.val ((j - first.val) / step.val) else rd (cell φ l) t.val j ⦄ := by
  unfold check.ring.lay check.ring.lay_loop
  refine index_loop _ (fun k (r : Slice (Lanes W)) => r.val.length = t.val.length ∧ ∀ l j, rd (cell φ l) r.val j =
      if l = c.val ∧ first.val ≤ j ∧ step.val ∣ j - first.val ∧ (j - first.val) / step.val < k then
        rd φ v.val ((j - first.val) / step.val) else rd (cell φ l) t.val j) _ _ _ _ (by simp) ⟨rfl, fun l j => by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨ls, hI⟩
    have hi : i.val < v.val.length := by simpa using hi
    have b : step.val * (i.val + 1) ≤ step.val * v.val.length := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at b
    have := t.property
    simp only [check.ring.lay_loop.body, e, bind_tc_ok]
    step with get_slice φ as ⟨u, hu⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨p, back, ep, eb⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [eb, ls], fun l j => ?_⟩
    rw [eb, Slice.set_val_eq, rd_set]
    by_cases q : j = i2.val
    · have d : (j - first.val) / step.val = i.val := by rw [q, e2, e1, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hs]
      have m : step.val ∣ j - first.val := ⟨i.val, by omega⟩
      rw [if_pos ⟨q, by omega⟩, hy, cell_set _ _ hc, d, ep, rd_get (φ := cell φ l), ← q, hI, d]
      by_cases g : l = c.val
      · rw [if_pos g, if_pos ⟨g, by omega, m, by omega⟩, hu]
      · rw [if_neg g, if_neg fun x => g x.1, if_neg fun x => g x.1]
    · rw [if_neg fun x => q x.1, hI]
      refine if_congr (and_congr_right fun _ => and_congr_right fun f => and_congr_right fun ⟨k, m⟩ => ?_) rfl rfl
      rw [m, Nat.mul_div_cancel_left _ hs]
      have : k ≠ i.val := fun x => q (by subst x; omega)
      omega
  · rintro it it' s e hI
    simp only [check.ring.lay_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩

variable (L : Polys.Laws (old I) φ)
include L
theorem zero_word : I.coredefaultDefaultInst.default ⦃ r => φ r = 0 ⦄ := L.zero
theorem of_word (a) : I.of a ⦃ r => φ r = w64 R a ⦄ := L.of a
theorem add_word (a b) : I.add a b ⦃ r => φ r = φ a + φ b ⦄ := L.add a b
theorem sub_word (a b) : I.sub a b ⦃ r => φ r = φ a - φ b ⦄ := L.sub a b
theorem double_spec (x : Lanes W) : check.ring.double I x ⦃ r => ∀ d < 8, cell φ d r = dbl (cell φ · x) d ⦄ := by
  unfold check.ring.double
  step with zero_word L as ⟨t, h⟩
  step with get_array φ as ⟨t1, h1⟩
  step with sub_word L as ⟨top, h0⟩
  step with get_array φ as ⟨t2, h2⟩
  step with add_word L as ⟨t3, h3⟩
  step with get_array φ as ⟨t4, h4⟩
  step with get_array φ as ⟨t5, h5⟩
  step with add_word L as ⟨t6, h6⟩
  step with get_array φ as ⟨t7, h7⟩
  step with add_word L as ⟨t8, h8⟩
  step with get_array φ as ⟨t9, h9⟩
  step with get_array φ as ⟨t10, h10⟩
  step with get_array φ as ⟨t11, h11⟩
  intro d hd
  have e : cell φ d (Array.make 8#usize [top, t3, t4, t6, t8, t9, t10, t11]) = rd φ [top, t3, t4, t6, t8, t9, t10, t11] d := rfl
  rw [e]
  interval_cases d <;> simp [rd, dbl, cell, *, sub_eq_add_neg]
theorem turned_spec (out : alloc.vec.Vec (Lanes W)) {n : ℕ} (hn : out.val.length = n) (h512 : n ≤ 512) (F : ℕ → ℕ → ℕ → R)
    (h0 : ∀ d < 8, ∀ t < n, rd (cell φ d) out.val t = F 0 d t) (hs : ∀ c t, ∀ d < 8, F (c + 1) d t = dbl (F c · t) d) :
    check.ring.turned I out ⦃ r => r.val.length = 8 * n ∧ ∀ c < 8, ∀ d < 8, ∀ t < n, rd (cell φ d) r.val (c * n + t) = F c d t ⦄ := by
  unfold check.ring.turned check.ring.turned_loop
  step as ⟨i1, e1⟩
  have e1' : i1.val = 7 * n := by rw [e1, ← hn]; rfl
  refine index_loop _ (fun k (r : alloc.vec.Vec (Lanes W)) => r.val.length = n + k ∧ ∀ d < 8, ∀ j < n + k,
    rd (cell φ d) r.val j = F (j / n) d (j % n)) _ _ _ _ (by simp) ⟨hn, fun d hd j hj => ?_⟩ ?_ ?_
  · have hj : j < n := hj
    rw [h0 d hd j hj, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  · rintro i it it' s hi e ⟨ls, hI⟩
    simp only [check.ring.turned_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨p, ep⟩
    step with double_spec L as ⟨y, hy⟩
    step as ⟨s', es⟩
    refine ⟨_, rfl, by simp [es, ls]; omega, fun d hd j hj => ?_⟩
    rw [es, rd_append]
    split
    · exact hI d hd j (by omega)
    · obtain rfl : j = n + i.val := by omega
      rw [ls, Nat.sub_self, ← rd_get (l := [y]) (by simp), List.getElem_cons_zero, hy d hd, Nat.add_div_left _ (by omega), Nat.add_mod_left,
        hs _ _ d hd]
      have (c : ℕ) (hc : c < 8) : cell φ c p = F (i.val / n) c (i.val % n) := by
        rw [← hI c hc _ (by omega), ep, rd_get (φ := cell φ c)]
      simp only [dbl, this 7 (by omega), this (d - 1) (by omega)]
  · rintro it it' s e ⟨ls, hI⟩
    simp only [check.ring.turned_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by omega, fun c hc d hd t ht => ?_⟩
    have : c * n ≤ 7 * n := Nat.mul_le_mul_right _ (by omega)
    rw [hI d hd _ (by omega), add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt ht,
      Nat.mod_eq_of_lt ht, zero_add]
theorem lanes_spec (p : Array U64 8#usize) : check.ring.lanes I p ⦃ r => ∀ c < 8, cell φ c r = rd (w64 R) p.val c ⦄ := by
  unfold check.ring.lanes check.ring.lanes_loop
  step with zero_word L as ⟨z, _⟩
  refine spec_bind (put_loop φ (·.val) _ 0 (rd (w64 R) p.val) _ _ _ (by simp) (by rw [len_array, Nat.zero_add]) ?_ ?_)
    fun r h => (spec_ok _).2 fun c hc => ?_
  · intro i it it' s _ hi e _ h
    simp only [check.ring.lanes_loop.body, e, bind_tc_ok]
    step with get_array (w64 R) as ⟨u, hu⟩
    step with of_word L as ⟨v, hv⟩
    step as ⟨y, hy⟩
    exact ⟨_, v, rfl, by simp [hy], hv.trans hu⟩
  · intro it it' t e
    simp [check.ring.lanes_loop.body, e]
  · rw [cell, h.2, if_pos (by simpa using hc), Nat.sub_zero]
theorem add_point_spec (t : Slice (Lanes W)) (a : Array W 256#usize) (p : Lanes W) (h : t.val.length = 256) :
    check.ring.add_point I t a p ⦃ r => r.val.length = 256 ∧ ∀ l < 8, ∀ i < 256,
      rd (cell φ l) r.val i = rd (cell φ l) t.val i + cell φ l p * rd φ a.val i ⦄ := by
  refine spec_mono (spec_all (n := 8) (P := fun l r => r.val.length = 256 ∧ ∀ i < 256,
    rd (cell φ l) r.val i = rd (cell φ l) t.val i + cell φ l p * rd φ a.val i) (by norm_num) fun l hl => ?_)
    fun _ h => ⟨(h 0 (by norm_num)).1, fun l hl => (h l hl).2⟩
  unfold check.ring.add_point check.ring.add_point_loop
  refine spec_mono (put_loop (cell φ l) (·.val) _ 0 (fun i => rd (cell φ l) t.val i + cell φ l p * rd φ a.val i) _ _ _ (by simp)
    (by simp [h]) ?_ ?_) fun r hr => ⟨hr.1.trans h, fun i hi => ?_⟩
  · intro i it it' s _ hi e ls hs
    simp only [check.ring.add_point_loop.body, e, bind_tc_ok]
    step with get_slice (cell φ l) as ⟨u, hu⟩
    step with get_array φ as ⟨v, hv⟩
    step with mul_lanes L as ⟨w, hw⟩
    step with add_lanes L as ⟨w', hw'⟩
    step as ⟨y, hy⟩
    exact ⟨_, w', rfl, by simp [hy], by rw [hw' l hl, hw l hl, cell_repeat _ hl, hu, hv, hs _ (by omega)]⟩
  · intro it it' t e
    simp [check.ring.add_point_loop.body, e]
  · rw [hr.2, if_pos (by simpa using hi), Nat.sub_zero]
theorem lay_twice_spec (t : Slice (Lanes W)) (c : Usize) (v : Slice W) {n : ℕ} (hc : c.val < 8) (hv : v.val.length = n)
    (h : t.val.length = 2 * n) : check.ring.lay_twice I t c v ⦃ r => r.val.length = 2 * n ∧ ∀ l, ∀ j < 2 * n, rd (cell φ l) r.val j =
      if l = c.val then (if j < n then rd φ v.val j else -rd φ v.val (j - n)) else rd (cell φ l) t.val j ⦄ := by
  unfold check.ring.lay_twice check.ring.lay_twice_loop
  refine index_loop _ (fun k (r : Slice (Lanes W)) => r.val.length = 2 * n ∧ ∀ l, ∀ j < 2 * n, rd (cell φ l) r.val j =
      if l = c.val ∧ (j < k ∨ n ≤ j ∧ j < n + k) then (if j < n then rd φ v.val j else -rd φ v.val (j - n)) else rd (cell φ l) t.val j)
    _ _ _ _ (by simp) ⟨h, fun l j _ => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro i it it' s hi e ⟨ls, hI⟩
    have hi : i.val < n := by simpa [hv] using hi
    have := t.property
    simp only [check.ring.lay_twice_loop.body, e, bind_tc_ok]
    step with get_slice φ as ⟨u, hu⟩
    step as ⟨p, back, ep, eb⟩
    step as ⟨y, hy⟩
    step with zero_word L as ⟨z, hz⟩
    step with get_slice φ as ⟨u', hu'⟩
    step with sub_word L as ⟨m, hm⟩
    step as ⟨i2, e2⟩
    have e2' : i2.val = n + i.val := by rw [e2, ← hv]; rfl
    have l1 : (back y).val.length = 2 * n := by simp [eb, ls]
    step as ⟨p', back', ep', eb'⟩
    step as ⟨y', hy'⟩
    refine ⟨_, rfl, by simp [eb', l1], fun l j hj => ?_⟩
    have one (j : ℕ) : rd (cell φ l) (back y).val j = if j = i.val ∧ l = c.val then rd φ v.val i.val else rd (cell φ l) s.val j := by
      rw [eb, Slice.set_val_eq, rd_set, hy, cell_set _ _ hc, ep, rd_get (φ := cell φ l), hu]
      by_cases q : j = i.val <;> by_cases g : l = c.val <;> simp [q, g] <;> omega
    rw [eb', Slice.set_val_eq, rd_set, hy', cell_set _ _ hc, ep', rd_get (φ := cell φ l), one, one, hI l _ (by omega), hI l j hj, hm, hz, hu',
      zero_sub, e2', l1]
    by_cases q : j = n + i.val
    · subst q
      rw [Nat.add_sub_cancel_left]
      split_ifs <;> first | rfl | omega
    · by_cases q' : j = i.val
      · subst q'
        split_ifs <;> first | rfl | omega
      · split_ifs <;> first | rfl | omega
  · rintro it it' s e ⟨ls, hI⟩
    simp only [check.ring.lay_twice_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ls, fun l j hj => ?_⟩
    have : (Slice.len v).val = n := by rw [← hv]; rfl
    rw [hI l j hj, this]
    exact if_congr (and_iff_left (by omega)) rfl rfl
theorem add_turns_spec (s : Lanes W) (u : Slice (Lanes W)) (a step : Usize) (b : Array (Lanes W) 8#usize)
    (h : step.val * 7 + a.val < u.val.length) : check.ring.add_turns I s u (a, step) b ⦃ r => ∀ d < 8,
      cell φ d r = cell φ d s + ∑ c ∈ range 8, rd (cell φ d) u.val (step.val * c + a.val) * rd (cell φ d) b.val c ⦄ := by
  unfold check.ring.add_turns check.ring.add_turns_loop
  refine index_loop _ (fun k (r : Lanes W) => ∀ d < 8,
    cell φ d r = cell φ d s + ∑ c ∈ range k, rd (cell φ d) u.val (step.val * c + a.val) * rd (cell φ d) b.val c) _ _ _ _ (by simp)
    (fun d _ => by simp) ?_ ?_
  · intro c it it' t hc e hI
    have b' : step.val * c.val ≤ step.val * 7 := Nat.mul_le_mul_left _ (by scalar_tac)
    have := u.property
    simp only [check.ring.add_turns_loop.body, e, bind_tc_ok]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step with get_lanes φ as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step with mul_lanes L as ⟨w, hw⟩
    step with add_lanes L as ⟨w', hw'⟩
    exact ⟨_, rfl, fun d hd => by rw [hw' d hd, hw d hd, hI d hd, hp, hq, rd_get (φ := cell φ d), sum_range_succ, e1, e0, add_assoc]⟩
  · intro it it' t e hI
    simp only [check.ring.add_turns_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
theorem point_product_spec (x y : Slice (Lanes W)) (t : Usize) {n : ℕ} (hx : x.val.length = n) (hy : y.val.length = 8 * n) (ht : t.val < n) :
    check.ring.point_product I x y t ⦃ r => ∀ d < 8,
      cell φ d r = ∑ c ∈ range 8, rd (cell φ d) y.val (c * n + t.val) * rd (cell φ c) x.val t.val ⦄ := by
  unfold check.ring.point_product check.ring.point_product_loop
  step with get_lanes φ as ⟨p, hp⟩
  step with get_lanes φ as ⟨q, hq⟩
  step with get_array φ as ⟨u, hu⟩
  step with mul_lanes L as ⟨w, hw⟩
  refine index_loop _ (fun k (r : Lanes W) => ∀ d < 8,
    cell φ d r = ∑ c ∈ range k, rd (cell φ d) y.val (c * n + t.val) * rd (cell φ c) x.val t.val) _ _ _ _ (by simp) (fun d hd => ?_) ?_ ?_
  · rw [hw d hd, cell_repeat _ hd, hp, hu, ← cell, hq]; simp
  · intro c it it' s hc e hI
    have b' : c.val * n ≤ 7 * n := Nat.mul_le_mul_right _ (by scalar_tac)
    have := y.property
    have ln : (Slice.len x).val = n := by rw [← hx]; rfl
    simp only [check.ring.point_product_loop.body, e, bind_tc_ok]
    step as ⟨i, e0⟩
    rw [ln] at e0
    step as ⟨i1, e1⟩
    step with get_lanes φ as ⟨p, hp⟩
    step with get_lanes φ as ⟨q, hq⟩
    step with get_array φ as ⟨u, hu⟩
    step with mul_lanes L as ⟨w, hw⟩
    step with add_lanes L as ⟨w', hw'⟩
    exact ⟨_, rfl, fun d hd => by rw [hw' d hd, hw d hd, hI d hd, cell_repeat _ hd, hp, hu, ← cell, hq, sum_range_succ, e1, e0]⟩
  · intro it it' s e hI
    simp only [check.ring.point_product_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

end Refine.LargeEngine.Power
