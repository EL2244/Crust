import Refine.SeedEngine.Proof.Lam.Base
/-! # The calls of lam that work coefficient by coefficient -/
noncomputable section
namespace Refine.SeedEngine.Polys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

theorem cell_past {N : Usize} {i : ℕ} (l : List (Array W N)) (h : N.val ≤ i) (j : ℕ) : rd (cell φ i) l j = 0 := by
  unfold rd; cases l[j]? with
  | none => rfl
  | some a => exact rd_past (by simpa using h)

theorem sm_set (l : List W) {i d : ℕ} (v : W) (hi : i < l.length) (hd : i < d) :
    sm x d (rd φ (l.set i v)) = sm x d (rd φ l) + (φ v - rd φ l i) * x ^ i := by
  rw [← sm_one _ hd, ← sm_add]
  refine sm_congr fun j _ => ?_
  rw [rd_set]
  by_cases c : j = i <;> simp [c, hi]
theorem small_facts {m : ℕ} {e : small.Small} (he : IsSmall e m) : e.m.val = m ∧ 2 ≤ m ∧ m ≤ 8 ∧ e.low.val < 2 ^ m ∧ e.low.val = lowTerms m := by
  obtain ⟨h, h1, h2⟩ := he
  rcases h with rfl | rfl | rfl <;> simp [h1, h2, lowTerms]

section
variable (L : Laws I φ)
include L
theorem zero_spec : lam.zero I ⦃ r => ∀ i, rd φ r.val i = 0 ⦄ :=
  spec_bind L.zero fun _ hz => (spec_ok _).2 (rd_repeat _ hz)
theorem read_spec (v : Slice U64) : lam.read I v ⦃ r => ∀ i < 256, rd φ r.val i = rd (w64 R) v.val i ⦄ := by
  unfold lam.read lam.read_loop
  step with zero_spec L as ⟨z, hz⟩
  step as ⟨n, hn⟩
  refine spec_mono (put_loop φ (·.val) _ 0 (rd (w64 R) v.val) _ _ _ (by simp) (by simp [hn]) ?_ ?_) fun r h i hi => ?_
  · intro i it it' t _ hi e _ h
    simp only [lam.read_loop.body, e, bind_tc_ok]
    step with get_slice (w64 R) as ⟨u, hu⟩
    step with Laws.of L as ⟨w, hw⟩
    step as ⟨y, hy⟩
    exact ⟨_, w, rfl, by simp [hy], hw.trans hu⟩
  · intro it it' t e
    simp [lam.read_loop.body, e]
  · rw [h.2]
    split
    · simp
    · rw [hz, rd_past (by scalar_tac)]
theorem plus_spec (a b : Array W 256#usize) : lam.plus I a b ⦃ r => ∀ i, rd φ r.val i = rd φ a.val i + rd φ b.val i ⦄ := by
  unfold lam.plus lam.plus_loop
  refine spec_mono (put_loop φ (·.val) _ 0 (fun i => rd φ a.val i + rd φ b.val i) _ _ _ (by simp) (by simp) ?_ ?_) fun r h i => ?_
  · intro i it it' t _ hi e _ h
    simp only [lam.plus_loop.body, e, bind_tc_ok]
    step with get_array φ as ⟨u, hu⟩
    step with get_array φ as ⟨v, hv⟩
    step with Laws.add L as ⟨w, hw⟩
    step as ⟨y, hy⟩
    exact ⟨_, w, rfl, by simp [hy], by rw [hw, hu, hv, h _ (by omega)]⟩
  · intro it it' t e
    simp [lam.plus_loop.body, e]
  · rw [h.2]
    split
    · simp
    · rw [rd_past (l := b.val) (by simp at *; omega), add_zero]
theorem minus_spec (a b : Array W 256#usize) : lam.minus I a b ⦃ r => ∀ i, rd φ r.val i = rd φ a.val i - rd φ b.val i ⦄ := by
  unfold lam.minus lam.minus_loop
  refine spec_mono (put_loop φ (·.val) _ 0 (fun i => rd φ a.val i - rd φ b.val i) _ _ _ (by simp) (by simp) ?_ ?_) fun r h i => ?_
  · intro i it it' t _ hi e _ h
    simp only [lam.minus_loop.body, e, bind_tc_ok]
    step with get_array φ as ⟨u, hu⟩
    step with get_array φ as ⟨v, hv⟩
    step with Laws.sub L as ⟨w, hw⟩
    step as ⟨y, hy⟩
    exact ⟨_, w, rfl, by simp [hy], by rw [hw, hu, hv, h _ (by omega)]⟩
  · intro it it' t e
    simp [lam.minus_loop.body, e]
  · rw [h.2]
    split
    · simp
    · rw [rd_past (l := b.val) (by simp at *; omega), sub_zero]
theorem add_scaled_spec (t : Slice W) (a : Array W 256#usize) (s : W) (h : 256 ≤ t.val.length) :
    lam.add_scaled I t a s ⦃ r => r.val.length = t.val.length ∧ ∀ i, rd φ r.val i = rd φ t.val i + rd φ a.val i * φ s ⦄ := by
  unfold lam.add_scaled lam.add_scaled_loop
  step as ⟨u, back, e1, e2, e3⟩
  have lu : u.val.length = 256 := e2
  refine spec_bind (put_loop φ (·.val) _ 0 (fun i => rd φ t.val i + rd φ a.val i * φ s) _ _ _ (by simp) (by simp [lu]) ?_ ?_) fun r hr => ?_
  · intro i it it' v _ hi e hl h
    simp only [lam.add_scaled_loop.body, e, bind_tc_ok]
    step with get_slice φ as ⟨p, hp⟩
    step with get_array φ as ⟨q, hq⟩
    step with Laws.mul L as ⟨w, hw⟩
    step with Laws.add L as ⟨w', hw'⟩
    step as ⟨y, hy⟩
    exact ⟨_, w', rfl, by simp [hy], by rw [hw', hw, hp, hq, h _ (by omega), e1, rd_slice, if_pos (by scalar_tac), Nat.zero_add]⟩
  · intro it it' t e
    simp [lam.add_scaled_loop.body, e]
  · refine (spec_ok _).2 ⟨by simp [e3], fun i => ?_⟩
    rw [e3, rd_setSlice _ _ _ _ (by omega), hr.1, lu, hr.2]
    by_cases c : i < 256
    · simp [c]
    · rw [if_neg (by omega), rd_past (l := a.val) (by simp; omega), zero_mul, add_zero]
theorem add_times_spec {N : Usize} (run : Array W N) (a : W) (y : Slice W) (h : N.val ≤ y.val.length) :
    lam.add_times I run a y ⦃ r => ∀ i < N.val, rd φ r.val i = rd φ run.val i + φ a * rd φ y.val i ⦄ := by
  unfold lam.add_times lam.add_times_loop
  refine spec_mono (put_loop φ (·.val) _ 0 (fun i => rd φ run.val i + φ a * rd φ y.val i) _ _ _ (by simp) (by simp) ?_ ?_) fun r h i hi => ?_
  · intro i it it' t _ hi e _ h
    simp only [lam.add_times_loop.body, e, bind_tc_ok]
    step with get_array φ as ⟨u, hu⟩
    step with get_slice φ as ⟨v, hv⟩
    step with Laws.mul L as ⟨w, hw⟩
    step with Laws.add L as ⟨w', hw'⟩
    step as ⟨y, hy⟩
    exact ⟨_, w', rfl, by simp [hy], by rw [hw', hw, hu, hv, h _ (by omega)]⟩
  · intro it it' t e
    simp [lam.add_times_loop.body, e]
  · rw [h.2]; simp [hi]
theorem quarter_spec (a : Slice (Array W 256#usize)) (s : Slice W) (h : s.val.length ≤ a.val.length) (part : Usize) (hp : part.val < 4) :
    lam.quarter I a s part ⦃ r => ∀ i < 64, rd φ r.val i = ∑ j ∈ range s.val.length, rd φ s.val j * rd (cell φ (64 * part.val + i)) a.val j ⦄ := by
  unfold lam.quarter lam.quarter_loop
  step with Laws.zero L as ⟨z, hz⟩
  refine index_loop _ (fun k (r : Array W 64#usize) => ∀ i < 64, rd φ r.val i = ∑ j ∈ range k, rd φ s.val j * rd (cell φ (64 * part.val + i)) a.val j)
    _ _ _ _ (by simp) (fun i _ => by simpa only [show (0#usize).val = 0 from rfl, range_zero, sum_empty] using rd_repeat _ hz i) ?_ ?_
  · intro j it it' t hj e ht
    simp only [lam.quarter_loop.body, e, bind_tc_ok]
    step as ⟨j', ej⟩
    subst ej
    step with get_slice φ as ⟨u, hu⟩
    step as ⟨p, hp'⟩
    step as ⟨i0, h0⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨v, hv, lv⟩
    rw [Array.val_to_slice] at hv
    have lv' : 64 ≤ v.val.length := by scalar_tac
    step with add_times_spec L as ⟨r, hr⟩
    refine ⟨_, rfl, fun i hi => ?_⟩
    rw [hr i hi, ht i hi, sum_range_succ, hu, hv, rd_slice, if_pos (by omega), h0, ← rd_get (φ := cell φ _) (by scalar_tac), hp']; rfl
  · intro it it' t e ht
    simp only [lam.quarter_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ht⟩
theorem combine_spec (a : Slice (Array W 256#usize)) (s : Slice W) (h : s.val.length ≤ a.val.length) :
    lam.combine I a s ⦃ r => ∀ i, rd φ r.val i = ∑ j ∈ range s.val.length, rd φ s.val j * rd (cell φ i) a.val j ⦄ := by
  unfold lam.combine lam.combine_loop
  step with zero_spec L as ⟨z, hz⟩
  refine index_loop _ (fun k (r : Array W 256#usize) => ∀ i < 64 * k, rd φ r.val i = ∑ j ∈ range s.val.length, rd φ s.val j * rd (cell φ i) a.val j)
    _ _ _ _ (by simp) (fun i hi => by simp at hi) ?_ ?_
  · intro k it it' t hk e ht
    simp only [lam.combine_loop.body, e, bind_tc_ok]
    step as ⟨i0, h0⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with range_array_mut as ⟨v, back, lv, _, hb⟩
    step with quarter_spec L as ⟨q, hq⟩
    step as ⟨q', e1⟩
    subst e1
    refine spec_bind (copy_spec _ _ _ (by simp; scalar_tac)) fun _ e2 => (spec_ok _).2 ?_
    subst e2
    refine ⟨_, rfl, fun i hi => ?_⟩
    rw [hb, rd_setSlice _ _ _ _ (by simp; scalar_tac), Array.val_to_slice, len_array]
    split
    · rw [hq _ (by scalar_tac), show 64 * k.val + (i - i0.val) = i by omega]
    · exact ht i (by scalar_tac)
  · intro it it' t e ht
    simp only [lam.combine_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun i => ?_⟩
    by_cases c : i < 256
    · exact ht i c
    · rw [rd_past (by simp; omega)]
      refine (sum_eq_zero fun j _ => ?_).symm
      rw [cell_past _ (by simp; omega), mul_zero]

omit L in
theorem reduce_math (root : modulusK x = 0) (w g o : ℕ → R) (g0 : ∀ i < 10, g i = 0) (g1 : ∀ i, 266 ≤ i → g i = 0)
    (g2 : ∀ i < 256, g (10 + i) = w (256 + i) - if i < 10 then g (264 + i) + g (261 + i) + g (256 + i) else 0)
    (ho : ∀ i < 256, o i = w i - (g (10 + i) + g (8 + i) + g (5 + i) + g i)) : sm x 256 o = sm x 512 w := by
  set G := sm x 256 fun i => g (10 + i) with hG
  set O := sm x 10 fun i => g (264 + i) + g (261 + i) + g (256 + i) with hO
  have shift (k : ℕ) (hk : k ≤ 10) : (sm x 256 fun i => g (10 - k + i)) + x ^ 256 * (sm x 10 fun i => g (266 - k + i)) = x ^ k * G := by
    have a := sm_split (x := x) 256 10 fun i => g (10 - k + i)
    have b := sm_split (x := x) k (266 - k) fun i => g (10 - k + i)
    rw [show k + (266 - k) = 256 + 10 by omega, a, sm_zero (d := k) fun i hi => g0 _ (by omega), zero_add,
      sm_cut (k := 256) (d := 266 - k) (by omega) fun i h _ => g1 _ (by omega)] at b
    rw [sm_congr (d := 10) (g := fun i => g (10 - k + (256 + i))) fun i _ => by congr 1; omega, b]
    exact congrArg _ (sm_congr fun i _ => congrArg g (by omega))
  have e0 := shift 0 (by omega)
  have e2 := shift 2 (by omega)
  have e5 := shift 5 (by omega)
  have e10 := shift 10 (by omega)
  simp only [Nat.reduceSub, Nat.zero_add] at e0 e2 e5 e10
  have eG : G = (sm x 256 fun i => w (256 + i)) - O := by
    rw [hG, sm_congr g2, sm_sub, sm_cut (k := 10) (by omega) fun i h _ => if_neg (by omega),
      sm_congr (d := 10) fun i hi => if_pos hi]
  rw [sm_add, sm_add] at hO
  rw [sm_congr ho, sm_sub, sm_add, sm_add, sm_add, sm_split 256 256 w]
  unfold modulusK at root
  linear_combination -e2 - e5 - e10 - (x ^ 10 + x ^ 5 + x ^ 2 + 1) * eG - x ^ 256 * hO + (O - sm x 256 fun i => w (256 + i)) * root
theorem reduce_spec (root : modulusK x = 0) (wide : Array W 512#usize) : lam.reduce I wide ⦃ r => ev φ x r = ev φ x wide ⦄ := by
  unfold lam.reduce lam.reduce_loop0 lam.reduce_loop1
  step with Laws.zero L as ⟨z, hz⟩
  step with zero_spec L as ⟨o, _⟩
  step with range_array_mut as ⟨v, back, lv, _, hb⟩
  step as ⟨u, hu, lu⟩
  step with copy_spec as ⟨u', e0⟩
  subst e0
  have h1 (j : ℕ) : rd φ (back u').val j = if 10 ≤ j ∧ j < 266 then rd φ wide.val (246 + j) else 0 := by
    rw [hb, rd_setSlice _ _ _ _ (by rw [len_array]; scalar_tac), rd_repeat _ hz, hu, rd_drop, Array.val_to_slice]
    simp only [List.length_drop, len_array]
    split_ifs <;> first | rfl | (congr 1; scalar_tac) | scalar_tac
  refine spec_bind (put_loop φ (·.val) _ 10 (fun i => rd φ wide.val (256 + i) - (rd φ (back u').val (264 + i) + rd φ (back u').val (261 + i) +
    rd φ (back u').val (256 + i))) _ _ _ (by simp) (by simp) ?_ ?_) fun high ⟨_, h2⟩ => ?_
  · intro i it it' t _ hi e _ h
    have : i.val < 10 := hi
    simp only [lam.reduce_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step with get_array φ as ⟨a1, f1⟩
    step as ⟨i2, e2⟩
    step with get_array φ as ⟨a2, f2⟩
    step with Laws.add L as ⟨a3, f3⟩
    step as ⟨i3, e3⟩
    step with get_array φ as ⟨a4, f4⟩
    step with Laws.add L as ⟨a5, f5⟩
    step as ⟨i4, e4⟩
    step with get_array φ as ⟨a6, f6⟩
    step with Laws.sub L as ⟨a7, f7⟩
    step as ⟨i5, e5⟩
    step as ⟨y, hy⟩
    refine ⟨_, a7, rfl, by simp [hy, e5], ?_⟩
    rw [f7, f6, f5, f4, f3, f2, f1, e1, e2, e3, e4, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h1 (10 + _), if_pos (by omega)]
    congr 2; omega
  · intro it it' t e
    simp [lam.reduce_loop0.body, e]
  refine spec_bind (put_loop φ (·.val) _ 0 (fun i => rd φ wide.val i - (rd φ high.val (10 + i) + rd φ high.val (8 + i) +
    rd φ high.val (5 + i) + rd φ high.val i)) _ _ _ (by simp) (by simp) ?_ ?_) fun out ⟨_, h3⟩ => ?_
  · intro i it it' t _ hi e _ h
    have : i.val < 256 := hi
    simp only [lam.reduce_loop1.body, e, bind_tc_ok]
    step with get_array φ as ⟨a0, f0⟩
    step as ⟨i1, e1⟩
    step with get_array φ as ⟨a1, f1⟩
    step as ⟨i2, e2⟩
    step with get_array φ as ⟨a2, f2⟩
    step with Laws.add L as ⟨a3, f3⟩
    step as ⟨i3, e3⟩
    step with get_array φ as ⟨a4, f4⟩
    step with Laws.add L as ⟨a5, f5⟩
    step with get_array φ as ⟨a6, f6⟩
    step with Laws.add L as ⟨a7, f7⟩
    step with Laws.sub L as ⟨a8, f8⟩
    step as ⟨y, hy⟩
    exact ⟨_, a8, rfl, by simp [hy], by rw [f8, f7, f6, f5, f4, f3, f2, f1, f0, e1, e2, e3]⟩
  · intro it it' t e
    simp [lam.reduce_loop1.body, e]
  refine spec_bind (L.wipes.array high) fun _ _ => (spec_ok _).2 ?_
  have n0 : (0#usize).val = 0 := rfl
  have n10 : (10#usize).val = 10 := rfl
  have n256 : (256#usize).val = 256 := rfl
  simp only [n0, n10, n256] at h2 h3
  refine reduce_math root (rd φ wide.val) (rd φ high.val) (rd φ out.val) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
  · rw [h2, if_neg (by omega), h1, if_neg (by omega)]
  · rw [h2, if_neg (by omega), h1, if_neg (by omega)]
  · rw [h2 (10 + i), h2 (264 + i), h2 (261 + i), h2 (256 + i), if_neg (c := _ ≤ 264 + i ∧ _) (by omega),
      if_neg (c := _ ≤ 261 + i ∧ _) (by omega), if_neg (c := _ ≤ 256 + i ∧ _) (by omega)]
    by_cases c : i < 10
    · rw [if_pos (by omega), if_pos c, Nat.add_sub_cancel_left]
    · rw [if_neg (by omega), if_neg c, h1, if_pos (by omega), sub_zero]; congr 1; omega
  · rw [h3, if_pos (by omega), Nat.sub_zero]

/-- Plane c of the output holds the lanes of plane c from lane 256 g on, with zeros past the end of the plane. -/
theorem planes_spec (points : Slice U64) (g : Usize) (out : Slice (Array W 256#usize)) {count : ℕ} (h0 : 0 < out.val.length)
    (hp : points.val.length = out.val.length * count) (hg : 256 * g.val ≤ count) :
    lam.planes I points g out ⦃ r => r.val.length = out.val.length ∧ ∀ c < out.val.length, ∀ a < 256,
      rd (cell φ a) r.val c = if 256 * g.val + a < count then rd (w64 R) points.val (c * count + (256 * g.val + a)) else 0 ⦄ := by
  unfold lam.planes lam.planes_loop
  have := points.property
  step as ⟨n, hn⟩
  have en : n.val = count := by rw [hn]; simp [hp, Nat.mul_div_cancel_left _ h0]
  refine index_loop _ (fun k (r : Slice (Array W 256#usize)) => r.val.length = out.val.length ∧ ∀ c < k, ∀ a < 256,
    rd (cell φ a) r.val c = if 256 * g.val + a < count then rd (w64 R) points.val (c * count + (256 * g.val + a)) else 0)
    _ _ _ _ (by simp) ⟨rfl, fun c hc => by simp at hc⟩ ?_ ?_
  · rintro c it it' t hc e ⟨hl, ht⟩
    simp only [lam.planes_loop.body, e, bind_tc_ok]
    have hc : c.val < out.val.length := by simpa using hc
    have b1 : (c.val + 1) * count ≤ out.val.length * count := Nat.mul_le_mul_right _ hc
    have b2 : (c.val + 1) * count = c.val * count + count := Nat.succ_mul ..
    have := out.property
    rw [← en] at b1 b2
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [e3] at e4
    step as ⟨s, hs, ls⟩
    step with read_spec L as ⟨p, hp'⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, hl], fun c' hc' a ha => ?_⟩
    rw [hy, Slice.set_val_eq, rd_set]
    split
    · rename_i h
      rw [cell, hp' a ha, hs, rd_slice, h.1, ← en]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
    · exact ht c' (by omega) a ha
  · rintro it it' t e ht
    simp only [lam.planes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ht⟩
theorem add_each_spec (t u v : Array W 256#usize) :
    lam.add_each I t u v ⦃ r => ∀ a, cell φ a r = cell φ a t + cell φ a u * cell φ a v ⦄ := by
  unfold lam.add_each lam.add_each_loop cell
  refine spec_mono (put_loop φ (·.val) _ 0 (fun i => rd φ t.val i + rd φ u.val i * rd φ v.val i) _ _ _ (by simp) (by simp) ?_ ?_) fun r h i => ?_
  · intro i it it' t _ hi e _ h
    simp only [lam.add_each_loop.body, e, bind_tc_ok]
    step with get_array φ as ⟨a, ha⟩
    step with get_array φ as ⟨b, hb⟩
    step with get_array φ as ⟨c, hc⟩
    step with Laws.mul L as ⟨w, hw⟩
    step with Laws.add L as ⟨w', hw'⟩
    step as ⟨y, hy⟩
    exact ⟨_, w', rfl, by simp [hy], by rw [hw', hw, ha, hb, hc, h _ (by omega)]⟩
  · intro it it' t e
    simp [lam.add_each_loop.body, e]
  · rw [h.2]
    split
    · simp
    · rw [rd_past (l := v.val) (by simp at *; omega), mul_zero, add_zero]
theorem add_row_products (z : R) (t u v : Slice (Array W 256#usize)) (c : Usize) (hc : c.val < u.val.length) (h : c.val + v.val.length ≤ t.val.length) :
    lam.add_products_loop0_loop0 I ⟨0#usize, v.len⟩ t u v c ⦃ r => r.val.length = t.val.length ∧ ∀ a, sm z t.val.length (rd (cell φ a) r.val) =
      sm z t.val.length (rd (cell φ a) t.val) + rd (cell φ a) u.val c.val * z ^ c.val * sm z v.val.length (rd (cell φ a) v.val) ⦄ := by
  unfold lam.add_products_loop0_loop0
  refine index_loop _ (fun k (r : Slice (Array W 256#usize)) => r.val.length = t.val.length ∧ ∀ a, sm z t.val.length (rd (cell φ a) r.val) =
      sm z t.val.length (rd (cell φ a) t.val) + rd (cell φ a) u.val c.val * z ^ c.val * sm z k (rd (cell φ a) v.val))
    _ _ _ _ (by simp) ⟨rfl, fun a => by simp [sm]⟩ ?_ ?_
  · rintro d it it' s hd e ⟨hl, hs⟩
    simp only [lam.add_products_loop0_loop0.body, e, bind_tc_ok]
    have hd : d.val < v.val.length := by simpa using hd
    have := t.property
    step as ⟨i, ei⟩
    step as ⟨p, back, ep, eb⟩
    step as ⟨q, eq⟩
    step as ⟨w, ew⟩
    step with add_each_spec L as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [eb, hl], fun a => ?_⟩
    rw [eb, Slice.set_val_eq, sm_set _ _ (by omega) (by omega), hs, hy, ep, eq, ew, rd_get (φ := cell φ a), rd_get (φ := cell φ a),
      rd_get (φ := cell φ a), sm_succ, ei, pow_add]
    ring
  · rintro it it' s e hs
    simp only [lam.add_products_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
/-- Lane by lane, as polynomials in z whose coefficients are the planes. -/
theorem add_products_spec (z : R) (t u v : Slice (Array W 256#usize)) (h : u.val.length + v.val.length ≤ t.val.length + 1) :
    lam.add_products I t u v ⦃ r => r.val.length = t.val.length ∧ ∀ a, sm z t.val.length (rd (cell φ a) r.val) =
      sm z t.val.length (rd (cell φ a) t.val) + sm z u.val.length (rd (cell φ a) u.val) * sm z v.val.length (rd (cell φ a) v.val) ⦄ := by
  unfold lam.add_products lam.add_products_loop0
  refine index_loop _ (fun k (r : Slice (Array W 256#usize)) => r.val.length = t.val.length ∧ ∀ a, sm z t.val.length (rd (cell φ a) r.val) =
      sm z t.val.length (rd (cell φ a) t.val) + sm z k (rd (cell φ a) u.val) * sm z v.val.length (rd (cell φ a) v.val))
    _ _ _ _ (by simp) ⟨rfl, fun a => by simp [sm]⟩ ?_ ?_
  · rintro c it it' s hc e ⟨hl, hs⟩
    simp only [lam.add_products_loop0.body, e, bind_tc_ok]
    have hc : c.val < u.val.length := by simpa using hc
    refine spec_bind (add_row_products L z s u v c hc (by omega)) fun y ⟨ly, hy⟩ => (spec_ok _).2 ⟨_, rfl, ly.trans hl, fun a => ?_⟩
    rw [hl] at hy
    rw [hy, hs, sm_succ]; ring
  · rintro it it' s e hs
    simp only [lam.add_products_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
theorem sub_low_spec (z : R) (e : small.Small) (hm : e.m.val ≤ 8) (rows : Slice (Array W 256#usize)) (top : Array W 256#usize) (k : Usize) {d : ℕ}
    (h : k.val + e.m.val ≤ d) (hd : d ≤ rows.val.length) : lam.sub_low I e rows top k ⦃ r => r.val.length = rows.val.length ∧ ∀ a,
      sm z d (rd (cell φ a) r.val) = sm z d (rd (cell φ a) rows.val) - cell φ a top * z ^ k.val * along z e.m.val fun c => (e.low.val.testBit c).toNat ⦄ := by
  unfold lam.sub_low lam.sub_low_loop
  refine index_loop _ (fun j (r : Slice (Array W 256#usize)) => r.val.length = rows.val.length ∧ ∀ a,
      sm z d (rd (cell φ a) r.val) = sm z d (rd (cell φ a) rows.val) - cell φ a top * z ^ k.val * along z j fun c => (e.low.val.testBit c).toNat)
    _ _ _ _ (by simp) ⟨rfl, fun a => by simp [along]⟩ ?_ ?_
  · rintro c it it' s hc e' ⟨hl, hs⟩
    simp only [lam.sub_low_loop.body, e', bind_tc_ok]
    have := rows.property
    step as ⟨i1, e1, _⟩
    step as ⟨i2, e2, _⟩
    have bit : (e.low.val.testBit c.val).toNat = i2.val := by
      rw [e2, UScalar.val_and, e1, show (1#u8).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
      rcases Nat.mod_two_eq_zero_or_one (e.low.val >>> c.val) with q | q <;> simp [q]
    split
    · rename_i q
      step as ⟨i3, e3⟩
      step as ⟨p, ep⟩
      step with minus_spec L as ⟨y, hy⟩
      step as ⟨i4, e4⟩
      step as ⟨w, ew⟩
      refine ⟨_, rfl, by simp [ew, hl], fun a => ?_⟩
      rw [ew, Slice.set_val_eq, sm_set _ _ (by omega) (by omega), hs, show cell φ a y = cell φ a p - cell φ a top from hy a, ep,
        rd_get (φ := cell φ a),
         along_sm, along_sm, sm_succ, bit, q, e3, e4, pow_add]
      simp only [show (1#u8).val = 1 from rfl, Nat.cast_one]
      ring
    · rename_i q
      refine (spec_ok _).2 ⟨_, rfl, hl, fun a => ?_⟩
      have : i2.val = 0 := by have := Bool.toNat_le (e.low.val.testBit c.val); scalar_tac
      rw [hs, along_sm, along_sm, sm_succ, bit, this]; simp
  · rintro it it' s e' hs
    simp only [lam.sub_low_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem lower_spec {m : ℕ} {z : R} (root : modulusE m z = 0) (e : small.Small) (he : IsSmall e m) (rows : Slice (Array W 256#usize))
    (h : rows.val.length = 2 * m - 1) : lam.lower I e rows ⦃ r => r.val.length = rows.val.length ∧
      ∀ a, sm z m (rd (cell φ a) r.val) = sm z (2 * m - 1) (rd (cell φ a) rows.val) ⦄ := by
  obtain ⟨em, m2, m8, lo, el⟩ := small_facts he
  unfold lam.lower lam.lower_loop
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (r : Slice (Array W 256#usize)) => r.val.length = rows.val.length ∧
    ∀ a, sm z (2 * m - 1 - k) (rd (cell φ a) r.val) = sm z (2 * m - 1) (rd (cell φ a) rows.val)) _ _ _ _ (by simp) ⟨rfl, fun a => rfl⟩ ?_ ?_
  · rintro k it it' s hk e' ⟨hl, hs⟩
    simp only [lam.lower_loop.body, e', bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨top, et⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    refine spec_bind (sub_low_spec L z ⟨e.m, e.low⟩ (by simpa [em] using m8) s top i6 (d := i4.val) (by dsimp only; omega) (by omega))
      fun y ⟨ly, hy⟩ => (spec_ok _).2 ⟨_, rfl, ly.trans hl, fun a => ?_⟩
    rw [← hs, show 2 * m - 1 - (k.val + 1) = i4.val by omega, show 2 * m - 1 - k.val = i4.val + 1 by omega, hy, sm_succ, et, rd_get (φ := cell φ a),
      show z ^ i4.val = z ^ i6.val * z ^ m by rw [← pow_add]; congr 1; omega]
    dsimp only
    rw [em, ← digits_along z lo, el]
    unfold modulusE at root
    linear_combination -rd (cell φ a) s.val i4.val * z ^ i6.val * root
  · rintro it it' s e' ⟨hl, hs⟩
    simp only [lam.lower_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl, fun a => by rw [← hs]; congr 1; omega⟩
end

theorem ev_zero {N : Usize} {r : Array W N} (h : ∀ i, rd φ r.val i = 0) : ev φ x r = 0 := sm_zero fun i _ => h i
theorem ev_plus {N : Usize} {r a b : Array W N} (h : ∀ i, rd φ r.val i = rd φ a.val i + rd φ b.val i) : ev φ x r = ev φ x a + ev φ x b := by
  rw [ev, ev, ev, ← sm_add]; exact sm_congr fun i _ => h i
theorem ev_minus {N : Usize} {r a b : Array W N} (h : ∀ i, rd φ r.val i = rd φ a.val i - rd φ b.val i) : ev φ x r = ev φ x a - ev φ x b := by
  rw [ev, ev, ev, ← sm_sub]; exact sm_congr fun i _ => h i
/-- A polynomial of a list, by its coefficients. -/
theorem rd_ev {N : Usize} (a : List (Array W N)) (j : ℕ) : rd (ev φ x) a j = sm x N.val fun i => rd (cell φ i) a j := by
  unfold rd; cases a[j]? with
  | none => exact (sm_zero fun _ _ => rfl).symm
  | some p => rfl
theorem ev_combine {r : Array W 256#usize} {a : List (Array W 256#usize)} {f : ℕ → R} {k : ℕ}
    (h : ∀ i, rd φ r.val i = ∑ j ∈ range k, f j * rd (cell φ i) a j) : ev φ x r = ∑ j ∈ range k, f j * rd (ev φ x) a j := by
  simp only [ev, rd_ev, sm, h, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

end Refine.SeedEngine.Polys
