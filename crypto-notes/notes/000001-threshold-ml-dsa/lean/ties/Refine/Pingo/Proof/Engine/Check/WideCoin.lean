import Refine.Pingo.Proof.Engine.Check.Wide
import Refine.Mldsa.Proof.Wipe
/-! # A vector at the coin -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open ControlFlow Rust.Scalar
variable (τ : Tower)

abbrev Leaves := Std.Array Run 27#usize
abbrev Sums := Std.Array (Std.Array U64 32#usize) 27#usize
theorem getV {α} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val]! := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [alloc.vec.Vec.index_slice_index, e, getElem!_pos]
theorem holes_or {a b c d m0 m1 m2 m3 : ℕ} (h0 : Holes m0 0 64) (h1 : Holes m1 1 64) (h2 : Holes m2 2 64) (h3 : Holes m3 3 64)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) :
    poly τ (a &&& m0 ||| b &&& m1 ||| c &&& m2 ||| d &&& m3) = cls τ 0 a + cls τ 1 b + cls τ 2 c + cls τ 3 d := by
  have bit {x m r p} (hx : x < 2 ^ 64) (h : Holes m r 64) (hp : (x &&& m).testBit p = true) : p % 4 = r := by
    rw [Nat.testBit_and, Bool.and_eq_true] at hp
    by_cases c : p < 64
    · simpa [h p c] using hp.2
    · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : 64 ≤ p)))] at hp; simp at hp
  rw [or_eq_xor, poly_xor, or_eq_xor, poly_xor, or_eq_xor, poly_xor, poly_holes τ _ (by norm_num) h0, poly_holes τ _ (by norm_num) h1,
    poly_holes τ _ (by norm_num) h2, poly_holes τ _ (by norm_num) h3]
  all_goals
    rintro p ⟨u, v⟩
    try simp only [Nat.testBit_or, Bool.or_eq_true] at u
  · have := bit ha h0 u; have := bit hb h1 v; omega
  · have := bit hc h2 v
    rcases u with u | u <;> [have := bit ha h0 u; have := bit hb h1 u] <;> omega
  · have := bit hd h3 v
    rcases u with (u | u) | u <;> [have := bit ha h0 u; have := bit hb h1 u; have := bit hc h2 u] <;> omega

/-- The leaves of the sums of blocks times factors. -/
theorem coin_leaves (factors : alloc.vec.Vec (Std.Array U32 27#usize)) (blocks : alloc.vec.Vec Leaves) (h : blocks.val.length ≤ factors.val.length)
    (leaves : Sums) : check.at_coin_loop1_loop1 ⟨0#usize, ext.LEAVES⟩ factors blocks leaves ⦃ r => ∀ l < 27, ∀ e < 32, poly τ (at2 r.val l e) =
      ∑ i ∈ range blocks.val.length, pl τ (blocks.val[i]!).val l e * plane τ ((factors.val[i]!).val[l]!).val ⦄ := by
  have L : ext.LEAVES.val = 27 := by simp [ext.LEAVES]
  let T (l e : ℕ) := ∑ i ∈ range blocks.val.length, pl τ (blocks.val[i]!).val l e * plane τ ((factors.val[i]!).val[l]!).val
  unfold check.at_coin_loop1_loop1
  refine index_loop _ (fun n (q : Sums) => ∀ l < n, ∀ e < 32, poly τ (at2 q.val l e) = T l e) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' q hl e g
    rw [L] at hl
    have hl' : l.val < (27#usize).val := hl
    have mid : check.at_coin_loop1_loop1_loop0 ⟨⟨0#usize, check.SIDE⟩, 4#usize⟩ factors blocks q l ⦃ r =>
        ∀ d < l.val + 1, ∀ e < 32, poly τ (at2 r.val d e) = T d e ⦄ := by
      unfold check.at_coin_loop1_loop1_loop0
      refine Sq.step_loop _ (fun n (r : Sums) => 4 ∣ n ∧ ∀ d, ∀ e < 32, d < l.val ∨ d = l.val ∧ e < n → poly τ (at2 r.val d e) = T d e)
        _ _ _ _ _ (by simp) (by simp) ⟨by simp, fun d e he c => g d (by simpa using c) e he⟩ ?_ ?_
      · rintro j it it' r hj e ⟨d4, g⟩
        rw [side] at hj ⊢
        obtain ⟨j4, e1, v1⟩ := addU j 4#usize (by simp; omega)
        replace v1 : j4.val = j.val + 4 := v1
        have first (s : Quad) : check.at_coin_loop1_loop1_loop0_loop0 ⟨0#usize, blocks.len⟩ factors blocks l j s ⦃ u =>
            ∀ k < 4, clsSum τ u k = clsSum τ s k + T l.val (j.val + k) ⦄ := by
          unfold check.at_coin_loop1_loop1_loop0_loop0
          refine index_loop _ (fun n (u : Quad) => ∀ k < 4, clsSum τ u k = clsSum τ s k +
            ∑ i ∈ range n, pl τ (blocks.val[i]!).val l.val (j.val + k) * plane τ ((factors.val[i]!).val[l.val]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
          · intro i it it' u hi e g
            replace hi : i.val < blocks.val.length := by simpa using hi
            simp only [check.at_coin_loop1_loop1_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, e1, getV blocks i hi,
              getV factors i (by omega), getA _ _ hl']
            step with four_spec _ j j4 v1 (by omega) as ⟨a, a1, a2⟩
            step with add_parts_spec τ u a (Array.repeat 4#usize (factors.val[i.val]!).val[l.val]!).to_slice a1.ge (by simp) as ⟨u', hu⟩
            exact ⟨_, rfl, fun k hk => by
              rw [hu k hk, g k hk, Finset.sum_range_succ, add_assoc, a2 k hk, to_slice_val, Sq.rep_get _ _ (show k < (4#usize).val from hk)]; rfl⟩
          · intro it it' u e g
            simp only [check.at_coin_loop1_loop1_loop0_loop0.body, e, bind_tc_ok, spec_ok]
            exact ⟨_, rfl, by simpa only [alloc.vec.Vec.len_val] using g⟩
        have second (s : Quad) : check.at_coin_loop1_loop1_loop0_loop1 ⟨0#usize, 4#usize⟩ r l j s ⦃ u => ∀ d k,
            poly τ (at2 u.val d k) = if d = l.val ∧ j.val ≤ k ∧ k < j.val + 4 then clsSum τ s (k - j.val) else poly τ (at2 r.val d k) ⦄ := by
          obtain ⟨m1, f1, h1⟩ := shl_holes 1#i32 1 rfl (by norm_num)
          obtain ⟨m2, f2, h2⟩ := shl_holes 2#i32 2 rfl (by norm_num)
          obtain ⟨m3, f3, h3⟩ := shl_holes 3#i32 3 rfl (by norm_num)
          have h0 : Holes ext.HOLES.val 0 64 := by rw [ext.HOLES]; exact (holes_all 0 (by norm_num)).1
          unfold check.at_coin_loop1_loop1_loop0_loop1
          refine index_loop _ (fun n (u : Sums) => ∀ d k, poly τ (at2 u.val d k) =
            if d = l.val ∧ j.val ≤ k ∧ k < j.val + n then clsSum τ s (k - j.val) else poly τ (at2 r.val d k)) _ _ _ _ (by simp)
            (fun d k => (if_neg (by simp)).symm) ?_ ?_
          · intro x it it' u hx e g
            have hx4 : x.val < 4 := hx
            obtain ⟨i, e2, v2⟩ := addU j x (by omega)
            have bi : i.val < (32#usize).val := by simp; omega
            simp (disch := decide) only [check.at_coin_loop1_loop1_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, e2, f1, f2, f3,
              getA _ _ hx, getA s, mutA _ _ hl', updA _ _ _ bi, spec_ok]
            refine ⟨_, rfl, fun d k => ?_⟩
            rw [Array.set_val_eq, at2_set _ _ (by have : u.val.length = 27 := u.property; omega) _ bi]
            by_cases c : d = l.val ∧ k = i.val
            · rw [if_pos c, if_pos (by omega), show k - j.val = x.val by omega]
              simp only [UScalar.val_or, UScalar.val_and]
              rw [holes_or τ h0 h1 h2 h3 (U64.lt_succ_max _) (U64.lt_succ_max _) (U64.lt_succ_max _) (U64.lt_succ_max _), clsSum]
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; rfl
            · rw [if_neg c, g]; congr 1; simp only [eq_iff_iff]; omega
          · intro it it' u e g
            simp only [check.at_coin_loop1_loop1_loop0_loop1.body, e, bind_tc_ok, spec_ok]
            exact ⟨_, rfl, g⟩
        simp only [check.at_coin_loop1_loop1_loop0.body, e, bind_tc_ok]
        step with first as ⟨s, hs⟩
        step with second as ⟨u, hu⟩
        rw [show min (j.val + (4#usize).val) 32 = j.val + 4 by simp; omega]
        refine ⟨_, rfl, by omega, fun d k hk c => ?_⟩
        rw [hu]
        split_ifs with t
        · rw [hs _ (by omega), clsSum_zero τ _ (by omega), zero_add, t.1, show j.val + (k - j.val) = k by omega]
        · exact g d k hk (by omega)
      · rintro it it' r e ⟨_, g⟩
        simp only [check.at_coin_loop1_loop1_loop0.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, fun d hd k hk => g d k hk (by rw [side]; omega)⟩
    simp only [check.at_coin_loop1_loop1.body, e, bind_tc_ok, steps check.SIDE 4#usize (by decide)]
    step with mid as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · intro it it' q e g
    simp only [check.at_coin_loop1_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun l hl => g l (L.symm ▸ hl)⟩

theorem at_coin_spec {v n X} (h : IsVector τ v n X) (ws : Slice ext.Ext) (size : Usize) (hl : ws.length ≤ 8) (hs : size.val ≤ n ∧ n < 2 ^ 28) :
    check.at_coin v ws size ⦃ r => ∃ o, r = .Ok o ∧ IsVector τ o size.val fun k =>
      if k < size.val then ∑ j ∈ range ws.length, extVal τ ws.val[j]! * X (j * size.val + k) else 0 ⦄ := by
  have vl : (v.planes.val[(0#usize).val]!).len.val = n := by simpa using h.1 0 (by norm_num)
  have wl : ws.val.length ≤ 8 := hl
  have l0 : check.at_coin_loop0 ⟨0#usize, ws.len⟩ ws (alloc.vec.Vec.new _) ⦃ f => f.val.length = ws.val.length ∧ ∀ i < ws.val.length, ∀ l < 27,
      plane τ ((f.val[i]!).val[l]!).val = leafOf τ (fun c => plane τ ((ws.val[i]!).val[c]!).val) l ⦄ := by
    unfold check.at_coin_loop0
    refine index_loop _ (fun m (f : alloc.vec.Vec (Std.Array U32 27#usize)) => f.val.length = m ∧ ∀ i < m, ∀ l < 27,
      plane τ ((f.val[i]!).val[l]!).val = leafOf τ (fun c => plane τ ((ws.val[i]!).val[c]!).val) l) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' f hi e ⟨g1, g2⟩
      replace hi : i.val < ws.val.length := by simpa using hi
      simp only [check.at_coin_loop0.body, e, bind_tc_ok, uncurry_apply_pair, getS ws i hi]
      step with ext_expand_spec τ as ⟨a, ha⟩
      step as ⟨f', hf⟩
      refine ⟨_, rfl, by simp [hf, g1], fun j hj l hl => ?_⟩
      rw [hf]
      by_cases c : j = i.val
      · rw [c, List.getElem!_append_right _ _ _ (by omega), g1, Nat.sub_self]; exact ha l hl
      · rw [List.getElem!_append_left _ _ _ (by omega)]; exact g2 j (by omega) l hl
    · rintro it it' f e g
      simp only [check.at_coin_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by simpa only [Slice.len_val] using g⟩
  have l1 (N k here : Usize) (hN : N.val = n) (hk : k.val < size.val) (hh : here.val ≤ 32) :
      check.at_coin_loop1_loop0 ⟨0#usize, ws.len⟩ v.planes size N (alloc.vec.Vec.new _) k here ⦃ b => b.val.length ≤ ws.val.length ∧
        (∀ i < ws.val.length, b.val.length ≤ i → n ≤ i * size.val + k.val) ∧ ∀ i < b.val.length, ∃ R : Runs,
          (∀ e < here.val, runAt τ R e = X (i * size.val + k.val + e)) ∧
          ∀ l < 27, ∀ e < 32, pl τ (b.val[i]!).val l e = leafOf τ (fun c => pl τ R.val c e) l ⦄ := by
    unfold check.at_coin_loop1_loop0
    refine index_loop _ (fun m (b : alloc.vec.Vec Leaves) => b.val.length ≤ m ∧ (∀ i < m, b.val.length ≤ i → n ≤ i * size.val + k.val) ∧
      ∀ i < b.val.length, ∃ R : Runs, (∀ e < here.val, runAt τ R e = X (i * size.val + k.val + e)) ∧
        ∀ l < 27, ∀ e < 32, pl τ (b.val[i]!).val l e = leafOf τ (fun c => pl τ R.val c e) l) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' b hi e ⟨g1, g2, g3⟩
      replace hi : i.val < ws.val.length := by simpa using hi
      have : i.val * size.val ≤ 7 * size.val := Nat.mul_le_mul_right _ (by omega)
      obtain ⟨i1, e1, v1⟩ := mulU i size (by omega)
      obtain ⟨i2, e2, v2⟩ := addU i1 k (by omega)
      simp only [check.at_coin_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, e1, e2]
      split_ifs with c
      · replace c : i2.val < n := hN ▸ c
        have bl : b.val.length = i.val := by
          by_contra ne
          have := g2 b.val.length (by omega) le_rfl
          have : b.val.length * size.val ≤ i.val * size.val := Nat.mul_le_mul_right _ g1
          omega
        step with vector_runs_spec τ h i2 here hh as ⟨R, hR⟩
        step with runs_expand_spec τ R as ⟨a, ha⟩
        step as ⟨b', hb⟩
        have l' : b'.val.length = i.val + 1 := by simp [hb, bl]
        refine ⟨_, rfl, l'.le, fun j hj hj' => by omega, fun j hj => ?_⟩
        rw [hb]
        by_cases t : j = i.val
        · rw [t, List.getElem!_append_right _ _ _ (by omega), bl, Nat.sub_self]
          exact ⟨R, fun e he => by rw [hR e (by omega), if_pos he, v2, v1], ha⟩
        · rw [List.getElem!_append_left _ _ _ (by omega)]; exact g3 j (by omega)
      · replace c : ¬ i2.val < n := hN ▸ c
        exact (spec_ok _).2 ⟨_, rfl, by omega, fun j hj hj' => if t : j = i.val then by rw [t]; omega else g2 j (by omega) hj', g3⟩
    · rintro it it' b e g
      simp only [check.at_coin_loop1_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by simpa only [Slice.len_val] using g⟩
  unfold check.at_coin
  rw [getA _ _ (by decide), bind_tc_ok]
  simp only [show ¬ (v.planes.val[(0#usize).val]!).len < size from fun c => by have : _ < size.val := c; omega, if_false, bind_tc_ok]
  refine spec_bind (vector_zero_spec size) ?_
  rintro _ ⟨o0, rfl, o1, -⟩
  simp only [branch_ok, bind_tc_ok]
  step with l0 as ⟨f, f1, f2⟩
  have len {o : check.Vector} (ho : Long o size.val) : (o.planes.val[(0#usize).val]!).len = size :=
    UScalar.eq_of_val_eq (by simpa using ho 0 (by norm_num))
  simp only [getA o0.planes 0#usize (by decide), bind_tc_ok, len o1, steps size check.SIDE (by rw [side]; norm_num)]
  refine spec_bind (Pₘ := fun r => Long r.1 size.val ∧ ∀ i < size.val, planes τ (fun c => (vat r.1 c i).val) =
    ∑ j ∈ range ws.length, extVal τ ws.val[j]! * X (j * size.val + i)) ?_ ?_
  · unfold check.at_coin_loop1
    refine Sq.step_loop _ (fun k (s : check.Vector × alloc.vec.Vec Leaves) => Long s.1 size.val ∧ ∀ i < k, planes τ (fun c => (vat s.1 c i).val) =
      ∑ j ∈ range ws.length, extVal τ ws.val[j]! * X (j * size.val + i)) _ _ _ _ _ (by simp [side]) (by simp) ⟨o1, by simp⟩ ?_ ?_
    · rintro k it it' ⟨o, b0⟩ hk e ⟨g1, g2⟩
      dsimp only at g1 g2
      simp only [check.at_coin_loop1.body, e, bind_tc_ok, uncurry_apply_pair, getA o.planes 0#usize (by decide), len g1, alloc.vec.Vec.clear]
      obtain ⟨x, ex, vx⟩ := subU size k hk.le
      obtain ⟨here, eh, hh⟩ : ∃ m, (if x < check.SIDE then ok x else ok check.SIDE : Result Usize) = ok m ∧ m.val = min 32 (size.val - k.val) := by
        have := side
        split_ifs with c
        · exact ⟨_, rfl, by have : x.val < check.SIDE.val := c; omega⟩
        · exact ⟨_, rfl, by have : ¬ x.val < check.SIDE.val := c; omega⟩
      simp only [ex, eh, bind_tc_ok]
      step with l1 _ k here vl hk (by omega) as ⟨b, b1, b2, b3⟩
      step with coin_leaves τ f b (by omega) as ⟨u, hu⟩
      step with gather_spec τ u as ⟨a, ha⟩
      step with vector_put_spec g1 k a here (by omega) (by omega) as ⟨o', l', ho⟩
      obtain ⟨z, hz⟩ := Mldsa.array_zeroize_returns (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
        (fun x => Mldsa.array_zeroize_returns _ (fun _ => ⟨_, rfl⟩) x) u
      simp only [hz, bind_tc_ok, spec_ok, side]
      refine ⟨_, rfl, l', fun i hi => ?_⟩
      by_cases c : i < k.val
      · rw [← g2 i c]; exact planes_congr τ fun d hd => by rw [ho d hd, if_neg (by omega)]
      · obtain ⟨e, rfl⟩ : ∃ e, i = k.val + e := ⟨i - k.val, by omega⟩
        have he : e < here.val := by omega
        choose! R R1 R2 using b3
        rw [planes_congr τ (q := fun c => at2 a.val c e) fun d hd => by rw [ho d hd, if_pos (by omega), Nat.add_sub_cancel_left]; rfl,
          ha e (show e < 32 by omega), leavesAt, leafSum_congr τ (q := fun l => ∑ i ∈ range b.val.length, leafOf τ (fun c => pl τ (R i).val c e) l *
            leafOf τ (fun c => plane τ ((ws.val[i]!).val[c]!).val) l) fun l hl => by
              rw [hu l hl e (by omega)]
              exact Finset.sum_congr rfl fun i hi => by
                have := Finset.mem_range.1 hi
                rw [R2 i this l hl e (by omega), f2 i (by omega) l hl], leaves_mul]
        refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono b1) (fun j hj => ?_) fun j hj => ?_
        · simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hj
          rw [h.2.2 _ (by have := b2 j hj.1 hj.2; omega), mul_zero]
        · rw [← add_assoc, ← R1 j (Finset.mem_range.1 hj) e he, mul_comm]; rfl
    · rintro it it' ⟨o, b⟩ e g
      simp only [check.at_coin_loop1.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, g⟩
  · rintro ⟨o, b⟩ ⟨g1, g2⟩
    obtain ⟨z, hz⟩ := Mldsa.each_returns (Array.Insts.ZeroizeZeroize 27#usize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))).zeroize (fun x => Mldsa.array_zeroize_returns _
        (fun x => Mldsa.array_zeroize_returns _ (fun _ => ⟨_, rfl⟩) x) x) b.val
    simp only [uncurry_apply_pair, alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hz, bind_tc_ok, spec_ok]
    exact ⟨o, rfl, g1, fun i hi => (g2 i hi).trans (if_pos hi).symm, fun i hi => if_neg (by omega)⟩

end Refine.Pingo.Eng
