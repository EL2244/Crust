import Refine.SeedEngine.Proof.Lam.StarMath
/-! # The parts of a star -/
noncomputable section
namespace Refine.SeedEngine.Polys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

section
variable (L : Laws I φ)
include L
theorem turned_spec (s : Slice U64) (i : Usize) (out : Array W 256#usize) (h : 256 * i.val + 256 ≤ s.val.length) :
    lam.turned I s i out ⦃ r => ∀ j, rd φ r.val j = turn (fun b => rd (w64 R) s.val (256 * i.val + b)) j ⦄ := by
  unfold lam.turned lam.turned_loop
  have := s.property
  step as ⟨i1, e1⟩
  step with get_slice (w64 R) as ⟨u, hu⟩
  step with Laws.of L as ⟨t, ht⟩
  step as ⟨o, ho⟩
  refine spec_mono (put_loop φ (·.val) _ 0 (fun j => -rd (w64 R) s.val (256 * i.val + (256 - j))) _ _ _ (by simp) (by simp) ?_ ?_) fun r h j => ?_
  · intro a it it' t h1 ha e _ _
    have h1 : 1 ≤ a.val := h1
    have ha : a.val < 256 := ha
    simp only [lam.turned_loop.body, e, bind_tc_ok]
    step with Laws.zero L as ⟨z, hz⟩
    step as ⟨j1, f1⟩
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    step with get_slice (w64 R) as ⟨v, hv⟩
    step with Laws.of L as ⟨w, hw⟩
    step with Laws.sub L as ⟨w', hw'⟩
    step as ⟨y, hy⟩
    refine ⟨_, w', rfl, by simp [hy], ?_⟩
    rw [hw', hz, hw, zero_sub, show ((v.val : ℕ) : R) = _ from hv]
    congr 2; omega
  · intro it it' t e
    simp [lam.turned_loop.body, e]
  · rw [h.2, turn]
    by_cases c : j = 0
    · rw [if_neg (by scalar_tac), if_pos c, ho, Array.set_val_eq, rd_set, if_pos ⟨c, by simp⟩, ht, show ((u.val : ℕ) : R) = _ from hu, e1]; rfl
    · rw [if_neg c]
      by_cases c' : j < 256
      · rw [if_pos (by scalar_tac), if_pos c']; rfl
      · rw [if_neg (by scalar_tac), if_neg c', rd_past (by simp; omega)]
theorem copies_spec (left : Array (lam.eight.Lanes W) 256#usize) (part : Slice U64) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ 8)
    (h : 256 ≤ part.val.length) : lam.copies I left part a b ⦃ r => ∀ j < 8, ∀ i < 256,
      rd (cell φ j) r.val i = if a.val ≤ j ∧ j < b.val then rd (w64 R) part.val i else rd (cell φ j) left.val i ⦄ := by
  unfold lam.copies lam.copies_loop
  refine spec_all (by norm_num) fun j hj => spec_mono (put_loop (cell φ j) (·.val) _ 0
    (fun i => if a.val ≤ j ∧ j < b.val then rd (w64 R) part.val i else rd (cell φ j) left.val i) _ _ _ (by simp) (by simp) ?_ ?_) fun r h i hi => ?_
  · intro i it it' t _ hi e _ h
    simp only [lam.copies_loop.body, e, bind_tc_ok]
    step as ⟨l, back, el, eb⟩
    step with range_array_mut as ⟨s, back', ls, _, eb'⟩
    step with get_slice (w64 R) as ⟨v, hv⟩
    step with Laws.of L as ⟨w, hw⟩
    refine spec_bind (fill_spec s w (L.clone w)) fun s1 h1 => (spec_ok _).2 ⟨_, back' s1, rfl, by simp [eb], ?_⟩
    rw [cell, eb', rd_setSlice _ _ _ _ (by simp [h1]; omega), h1, List.length_replicate, rd_replicate', ls]
    split
    · rw [if_pos (by omega), if_pos (by omega), hw]; exact hv
    · rw [if_neg (by omega), ← h _ (by omega), ← rd_get (φ := cell φ j) (by scalar_tac), el]; rfl
  · intro it it' t e
    simp [lam.copies_loop.body, e]
  · rw [h.2]; simp [hi]
theorem lay_spec (left : Array (lam.eight.Lanes W) 256#usize) (v : Slice U64) (m len : Usize) (hm : Degree m.val) (hl : len.val * m.val ≤ 8)
    (h : 256 * len.val ≤ v.val.length) : lam.lay I left v m len ⦃ r => ∀ j < 8, j / m.val < len.val → ∀ i < 256,
      rd (cell φ j) r.val i = rd (w64 R) v.val (256 * (j / m.val) + i) ⦄ := by
  unfold lam.lay lam.lay_loop
  refine index_loop _ (fun k (r : Array (lam.eight.Lanes W) 256#usize) => ∀ j < 8, j / m.val < k → ∀ i < 256,
      rd (cell φ j) r.val i = rd (w64 R) v.val (256 * (j / m.val) + i)) _ _ _ _ (by simp) (fun j _ h => by simp at h) ?_ ?_
  · intro t it it' s ht e hs
    simp only [lam.lay_loop.body, e, bind_tc_ok]
    have := v.property
    have b1 : (t.val + 1) * m.val ≤ 8 := (Nat.mul_le_mul_right _ ht).trans hl
    have b2 : (t.val + 1) * m.val = t.val * m.val + m.val := Nat.succ_mul ..
    step as ⟨i0, e0⟩
    have b3 : i0.val + 256 ≤ v.val.length := by omega
    step as ⟨s0, h0, l0⟩
    have b4 : 256 ≤ s0.val.length := by rw [h0, List.length_drop]; omega
    step as ⟨s1, h1, l1⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [e2] at e3
    refine spec_bind (copies_spec L s s1 i1 i3 (by omega) (by omega) (by scalar_tac)) fun y hy => (spec_ok _).2 ⟨_, rfl, fun j hj hj' i hi => ?_⟩
    have q : (i1.val ≤ j ∧ j < i3.val) ↔ j / m.val = t.val := by rcases hm with q | q | q <;> rw [q] at e1 e3 ⊢ <;> omega
    rw [hy j hj i hi]
    split
    · rw [h1, rd_slice, if_pos (by simpa using hi), h0, rd_drop, q.1 ‹_›, e0, Nat.zero_add]
    · exact hs j hj (by omega) i hi
  · intro it it' s e hs
    simp only [lam.lay_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
/-- The lanes of right hold the planes of the polynomials S d l at 1 / X, and zeros past the last one. -/
def Holds (φ : W → R) (m n : ℕ) (S : ℕ → ℕ → ℕ → R) (right : List (Array (lam.eight.Lanes W) 256#usize)) : Prop :=
  ∀ k, ∀ j < 8, ∀ a, rd (cell (cell φ j) a) right k = if 8 / m * k + j / m < n then turn (S (j % m) (8 / m * k + j / m)) a else 0
theorem meet_spec (sum : Array (lam.eight.Lanes W) 512#usize) (v : Slice U64) (right : Slice (Array (lam.eight.Lanes W) 256#usize)) (m : Usize)
    (left : Array (lam.eight.Lanes W) 256#usize) (room : lam.eight.Room W) (hr : Roomy room) (hm : Degree m.val) {n : ℕ} {S : ℕ → ℕ → ℕ → R}
    (hv : v.val.length = 256 * n) (hc : ∀ k < right.val.length, 8 / m.val * k < n) (hS : Holds φ m.val n S right.val) :
    lam.meet I sum v right m left room ⦃ r _ room' => Roomy room' ∧ ∀ j < 8, ∀ a < 256, rd (cell φ j) r.val a - rd (cell φ j) r.val (256 + a) =
      ∑ k ∈ range right.val.length, if 8 / m.val * k + j / m.val < n then
        meets (fun i => rd (w64 R) v.val (256 * (8 / m.val * k + j / m.val) + i)) (S (j % m.val) (8 / m.val * k + j / m.val)) a else 0 ⦄ := by
  unfold lam.meet lam.meet_loop
  have m0 : 0 < m.val ∧ m.val ≤ 8 := by rcases hm with q | q | q <;> omega
  step as ⟨n', en⟩
  have en : n'.val = n := by rw [en]; simp [hv]
  step as ⟨side, es⟩
  have es : side.val = 8 / m.val := es
  have sm8 : side.val * m.val = 8 := by rcases hm with q | q | q <;> rw [es, q]
  step with lend_array as ⟨s, back, e0, eb⟩
  step with lanes_default L as ⟨z, hz⟩
  refine spec_bind (fill_spec s z (lanes_clone L z)) fun s1 h1 => ?_
  rw [← es] at hc ⊢
  refine index_loop _ (fun c (r : Array (lam.eight.Lanes W) 512#usize × Array (lam.eight.Lanes W) 256#usize × lam.eight.Room W) => Roomy r.2.2 ∧
    ∀ j < 8, ∀ a < 256, rd (cell φ j) r.1.val a - rd (cell φ j) r.1.val (256 + a) = ∑ k ∈ range c, if side.val * k + j / m.val < n then
      meets (fun i => rd (w64 R) v.val (256 * (side.val * k + j / m.val) + i)) (S (j % m.val) (side.val * k + j / m.val)) a else 0) _ _ _ _ (by simp)
    ⟨hr, fun j _ a _ => ?first⟩ ?_ ?_
  case first =>
    dsimp only
    rw [eb _ (by rw [h1, List.length_replicate, e0, len_array]; rfl), h1, rd_replicate _ (hz j), rd_replicate _ (hz j)]; simp
  · rintro k it it' ⟨t, lf, rm⟩ hk e ⟨hr, ht⟩
    have hk : k.val < right.val.length := by simpa using hk
    have b0 := hc _ hk
    have := v.property
    have b1 : 256 * side.val * k.val = 256 * (side.val * k.val) := Nat.mul_assoc ..
    have b2 : side.val ≤ 8 := by rw [es]; exact Nat.div_le_self ..
    simp only [lam.meet_loop.body, e, bind_tc_ok]
    step as ⟨i0, f0⟩
    rw [← f0] at b1
    step as ⟨i1, f1⟩
    step as ⟨u, hu, lu⟩
    step as ⟨i2, f2⟩
    step as ⟨i3, f3⟩
    step as ⟨i4, f4⟩
    refine spec_bind (lay_spec L lf u m i4 hm (sm8 ▸ Nat.mul_le_mul_right _ (by omega)) (by scalar_tac)) fun lf' hl => ?_
    step as ⟨b, hb⟩
    step with room_conv L as ⟨rm', t', hr', ht'⟩
    refine ⟨_, rfl, hr', fun j hj a ha => ?_⟩
    have hb' (i : ℕ) : rd (cell φ j) b.val i = _ := ((hb ▸ rd_get (φ := cell (cell φ j) i) hk :) ).trans (hS k j hj i)
    rw [← es] at hb'
    dsimp only
    rw [ht' j hj, ht' j hj, sum_range_succ, ← ht j hj a ha, add_sub_add_comm]
    congr 1
    split
    · rename_i q
      have : j / m.val < side.val := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      refine conv_turn (fun i hi => rd_past (by simpa using hi)) (fun i hi => ?_) (fun i => by rw [hb', if_pos q]) ha
      rw [hl j hj (by omega) i hi, hu, rd_drop]
      congr 1; omega
    · rename_i q
      rw [conv_zero _ fun i => by rw [hb', if_neg q], conv_zero _ fun i => by rw [hb', if_neg q], sub_zero]
  · rintro it it' ⟨t, lf, rm⟩ e h
    simp only [lam.meet_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem add_lanes_spec (z : R) (rows : Slice (Array W 256#usize)) (both : lam.eight.Lanes W) (a c m : Usize) (ha : a.val < 256) (hm : 0 < m.val)
    (h : c.val + m.val ≤ rows.val.length) : lam.add_lanes I rows both a c m ⦃ r => r.val.length = rows.val.length ∧ ∀ i,
      sm z rows.val.length (rd (cell φ i) r.val) = sm z rows.val.length (rd (cell φ i) rows.val) +
        if i = a.val then ∑ j ∈ range 8, cell φ j both * z ^ (c.val + j % m.val) else 0 ⦄ := by
  unfold lam.add_lanes lam.add_lanes_loop
  refine index_loop _ (fun k (r : Slice (Array W 256#usize) × lam.eight.Lanes W) => r.2 = both ∧ r.1.val.length = rows.val.length ∧ ∀ i,
      sm z rows.val.length (rd (cell φ i) r.1.val) = sm z rows.val.length (rd (cell φ i) rows.val) +
        if i = a.val then ∑ j ∈ range k, cell φ j both * z ^ (c.val + j % m.val) else 0) _ _ _ _ (by simp) ⟨rfl, rfl, fun i => by simp⟩ ?_ ?_
  · rintro j it it' ⟨s, b⟩ hj e ⟨rfl, hl, hs⟩
    dsimp only at hl hs
    simp only [lam.add_lanes_loop.body, e, bind_tc_ok]
    have := rows.property
    have := Nat.mod_lt j.val hm
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨p, hp⟩
    step with get_array φ as ⟨u, hu⟩
    step with get_array φ as ⟨v, hv⟩
    step with Laws.add L as ⟨w, hw⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨q, back, hq, hb⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, rfl, by simp [hb, hl], fun i => ?_⟩
    have : i3 = i1 := by scalar_tac
    subst this
    dsimp only
    rw [hb, Slice.set_val_eq, sm_set _ _ (by omega) (by omega), hs, ← rd_get (φ := cell φ i) (by omega), ← hq, cell, cell, hy, Array.set_val_eq, rd_set]
    by_cases c' : i = a.val
    · rw [if_pos c', if_pos c', if_pos ⟨c', by simpa using ha⟩, sum_range_succ, hw, hu, hv, hp, ← hq, c', e3, e2, cell]; ring
    · rw [if_neg c', if_neg c', if_neg fun h => c' h.1]; ring
  · rintro it it' ⟨s, b⟩ e ⟨-, h⟩
    simp only [lam.add_lanes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem gather_spec (z : R) (rows : Slice (Array W 256#usize)) (sum : Array (lam.eight.Lanes W) 512#usize) (c m : Usize) (hm : 0 < m.val)
    (h : c.val + m.val ≤ rows.val.length) : lam.gather I rows sum c m ⦃ r => r.val.length = rows.val.length ∧ ∀ i < 256,
      sm z rows.val.length (rd (cell φ i) r.val) = sm z rows.val.length (rd (cell φ i) rows.val) +
        ∑ j ∈ range 8, (rd (cell φ j) sum.val i - rd (cell φ j) sum.val (256 + i)) * z ^ (c.val + j % m.val) ⦄ := by
  unfold lam.gather lam.gather_loop
  refine index_loop _ (fun k (r : Slice (Array W 256#usize)) => r.val.length = rows.val.length ∧ ∀ i,
      sm z rows.val.length (rd (cell φ i) r.val) = sm z rows.val.length (rd (cell φ i) rows.val) +
        if i < k then ∑ j ∈ range 8, (rd (cell φ j) sum.val i - rd (cell φ j) sum.val (256 + i)) * z ^ (c.val + j % m.val) else 0)
    _ _ _ _ (by simp) ⟨rfl, fun i => by simp⟩ ?_ ?_
  · rintro a it it' s ha e ⟨hl, hs⟩
    have ha : a.val < 256 := ha
    simp only [lam.gather_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨i0, e0⟩
    step as ⟨v, hv⟩
    refine spec_bind (spec_all (n := 8) (by norm_num) fun l hl => (L.lane hl).sub u v) fun w hw => ?_
    refine spec_bind (add_lanes_spec L z s w a c m ha hm (by omega)) fun y ⟨ly, hy⟩ => (spec_ok _).2 ⟨_, rfl, ly.trans hl, fun i => ?_⟩
    rw [hl] at hy
    rw [hy, hs, add_assoc]
    congr 1
    by_cases q : i = a.val
    · rw [if_neg (by omega), if_pos q, if_pos (by omega), zero_add]
      refine sum_congr rfl fun j hj => ?_
      rw [hw j (mem_range.1 hj), hu, hv, rd_get (φ := cell φ j), rd_get (φ := cell φ j), e0, q]
    · rw [if_neg q, add_zero]
      exact if_congr (by omega) rfl rfl
  · rintro it it' s e ⟨hl, h⟩
    simp only [lam.gather_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl, fun i hi => by rw [h, if_pos (by simpa using hi)]⟩
end

end Refine.SeedEngine.Polys
