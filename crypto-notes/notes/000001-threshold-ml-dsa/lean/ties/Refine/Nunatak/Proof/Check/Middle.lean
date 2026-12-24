import Refine.Nunatak.Proof.Check.Sums
/-! # The middle levels -/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Refine.Mldsa Finset
open _root_.Nunatak.Engine.Check (rel width blocks count offset vecAt IsNode lag ext takeAt block least before)

variable {F B : Type} {fi : nunatak.field.Field F B} {R : Reading F B}
/-- V in lane form: the sum over lanes y of a_y times row y of the table, rows of s scalars. -/
def laneForm (R : Reading F B) (v : List B) (a : List F) (s : ℕ) : ℕ → R.E :=
  fun i => ∑ y ∈ range 16, rd R a y * R.φ (tab R v (y * s + i))
theorem lanes_val : nunatak.params.LANES.val = 16 := by simp [nunatak.params.LANES]
/-- The two loops that fill the diagonal and the pairs, for any products of blocks. -/
theorem pairs_loop (body : Span × alloc.vec.Vec F → Result (ControlFlow (Span × alloc.vec.Vec F) (alloc.vec.Vec F)))
    (S : ℕ → ℕ → R.E) (l : Usize) (s : alloc.vec.Vec F) (hs : s.val.length = l.val * l.val) (ws : Wf R s.val)
    (turn : ∀ (k : Usize) it it' (y : alloc.vec.Vec F), k.val < l.val → nextOf it = ok (some k, it') →
      y.val.length = l.val * l.val → Wf R y.val → body (it, y) ⦃ r => ∃ y', r = .cont (it', y') ∧
        y'.val.length = y.val.length ∧ Wf R y'.val ∧ ∀ j, rd R y'.val j =
          if k.val * l.val + (k.val + 1) ≤ j ∧ j < k.val * l.val + l.val then S k.val (j - k.val * l.val) else rd R y.val j ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (.done y)) :
    loop body (⟨0#usize, l⟩, s) ⦃ y => y.val.length = l.val * l.val ∧ Wf R y.val ∧
      ∀ k k', k < k' → k' < l.val → rd R y.val (k * l.val + k') = S k k' ⦄ := by
  refine index_loop _ (fun n (y : alloc.vec.Vec F) => y.val.length = l.val * l.val ∧ Wf R y.val ∧
    ∀ k k', k < n → k < k' → k' < l.val → rd R y.val (k * l.val + k') = S k k') _ _ l s (by simp)
    ⟨hs, ws, fun _ _ h => by simp at h⟩ (fun i it it' y hi e ⟨a, b, c⟩ => ?_) fun it it' y e ⟨a, b, c⟩ => ?_
  · refine spec_mono (turn i it it' y hi e a b) ?_
    rintro _ ⟨y', rfl, a', b', c'⟩
    refine ⟨_, rfl, a'.trans a, b', fun k k' h₁ h₂ h₃ => ?_⟩
    rw [c']
    by_cases x : k = i.val
    · rw [x, if_pos (by omega), Nat.add_sub_cancel_left]
    · have := block_le (b := l.val) (show k < i.val by omega)
      rw [if_neg (by omega), c k k' (by omega) h₂ h₃]
  · rw [hd it it' y e]; exact .ret ⟨_, rfl, a, b, fun k k' h₁ h₂ => c k k' (by omega) h₁ h₂⟩

variable (L : Laws fi R)
include L
theorem inner_spec (a b : Slice F) (i j n : Usize) (ha : i.val + n.val ≤ a.val.length) (hb : j.val + n.val ≤ b.val.length)
    (wa : Wf R a.val) (wb : Wf R b.val) : nunatak.proof.inner fi a b i j n ⦃ x => R.wf x ∧
      R.val x = ∑ e ∈ range n.val, rd R a.val (i.val + e) * rd R b.val (j.val + e) ⦄ := by
  have zero := L.zero; have add := L.add; have mul := L.mul; have sa := @slice_at F B R
  unfold nunatak.proof.inner nunatak.proof.inner_loop
  step with zero as ⟨g, wg, eg⟩
  refine spec_mono (sum_loop _ (fun e => rd R a.val (i.val + e) * rd R b.val (j.val + e)) _ _ g (by simp) wg
    (fun k it it' y _ hk e wy => ?_) fun it it' y e => by
      simp only [nunatak.proof.inner_loop.body, e, bind_tc_ok]; rfl) fun y h => ⟨h.1, by simpa [eg] using h.2⟩
  simp only [nunatak.proof.inner_loop.body, e, bind_tc_ok]
  step as ⟨p, hp⟩
  step with sa as ⟨t, wt, et⟩
  step as ⟨q, hq⟩
  step with sa as ⟨t1, wt1, et1⟩
  step with mul as ⟨t2, wt2, et2⟩
  step with add as ⟨t3, wt3, et3⟩
  exact ⟨_, rfl, wt3, by rw [et3, et2, et, et1, hp, hq]⟩
theorem inner_of_sums_spec (a b : Slice F) (i j n : Usize) (ha : i.val + n.val ≤ a.val.length)
    (hb : j.val + n.val ≤ a.val.length) (hl : b.val.length = a.val.length) (wa : Wf R a.val) (wb : Wf R b.val) :
    nunatak.proof.inner_of_sums fi a b i j n ⦃ x => R.wf x ∧ R.val x = ∑ e ∈ range n.val,
      (rd R a.val (i.val + e) + rd R a.val (j.val + e)) * (rd R b.val (i.val + e) + rd R b.val (j.val + e)) ⦄ := by
  have zero := L.zero; have add := L.add; have mul := L.mul; have sa := @slice_at F B R
  unfold nunatak.proof.inner_of_sums nunatak.proof.inner_of_sums_loop
  step with zero as ⟨g, wg, eg⟩
  refine spec_mono (sum_loop _ (fun e => (rd R a.val (i.val + e) + rd R a.val (j.val + e)) *
    (rd R b.val (i.val + e) + rd R b.val (j.val + e))) _ _ g (by simp) wg
    (fun k it it' y _ hk e wy => ?_) fun it it' y e => by
      simp only [nunatak.proof.inner_of_sums_loop.body, e, bind_tc_ok]; rfl) fun y h => ⟨h.1, by simpa [eg] using h.2⟩
  simp only [nunatak.proof.inner_of_sums_loop.body, e, bind_tc_ok]
  step as ⟨p, hp⟩
  step with sa as ⟨t, wt, et⟩
  step as ⟨q, hq⟩
  step with sa as ⟨t1, wt1, et1⟩
  step with add as ⟨t2, wt2, et2⟩
  step as ⟨p', hp'⟩
  step with sa as ⟨t3, wt3, et3⟩
  step as ⟨q', hq'⟩
  step with sa as ⟨t4, wt4, et4⟩
  step with add as ⟨t5, wt5, et5⟩
  step with mul as ⟨t6, wt6, et6⟩
  step with add as ⟨t7, wt7, et7⟩
  exact ⟨_, rfl, wt7, by rw [et7, et6, et5, et4, et3, et2, et, et1, hp, hq, hp', hq']⟩
theorem diagonal_lanes_spec (us : Slice F) (v : Slice B) (a : Slice F) (i n : Usize) (hu : i.val + n.val ≤ us.val.length)
    (hv : v.val.length = 16 * us.val.length) (ha : a.val.length = 16) (wu : Wf R us.val) (wv : SWf R v.val) (wa : Wf R a.val) :
    nunatak.proof.diagonal_lanes fi us v a i n ⦃ x => R.wf x ∧ R.val x =
      ∑ e ∈ range n.val, rd R us.val (i.val + e) * laneForm R v.val a.val us.val.length (i.val + e) ⦄ := by
  have zero := L.zero; have add := L.add; have mul := L.mul; have scale := L.scale
  have sa := @slice_at F B R; have ta := @table_at F B R
  have row (o : Usize) (x : F) (ho : o.val + us.val.length ≤ v.val.length) (wx : R.wf x) :
      nunatak.proof.diagonal_lanes_loop0_loop0 fi ⟨0#usize, n⟩ us v i o x ⦃ y => R.wf y ∧ R.val y = R.val x +
        ∑ e ∈ Ico (0#usize).val n.val, rd R us.val (i.val + e) * R.φ (tab R v.val (o.val + (i.val + e))) ⦄ := by
    unfold nunatak.proof.diagonal_lanes_loop0_loop0
    refine sum_loop _ _ _ n x (by simp) wx (fun k it it' y _ hk e wy => ?_) fun it it' y e => by
      simp only [nunatak.proof.diagonal_lanes_loop0_loop0.body, e, bind_tc_ok]; rfl
    simp only [nunatak.proof.diagonal_lanes_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    step with sa as ⟨t, wt, et⟩
    step as ⟨q, hq⟩
    step as ⟨q', hq'⟩
    step with ta as ⟨t1, wt1, et1⟩
    step with scale as ⟨t2, wt2, et2⟩
    step with add as ⟨t3, wt3, et3⟩
    exact ⟨_, rfl, wt3, by rw [et3, et2, et, et1, hp, hq', hq, Nat.add_assoc]⟩
  unfold nunatak.proof.diagonal_lanes nunatak.proof.diagonal_lanes_loop0
  step with zero as ⟨g, wg, eg⟩
  refine spec_mono (sum_loop _ (fun y => rd R a.val y * ∑ e ∈ range n.val,
    rd R us.val (i.val + e) * R.φ (tab R v.val (y * us.val.length + (i.val + e)))) _ _ g (by simp) wg
    (fun y it it' x _ hy e wx => ?_) fun it it' y e => by
      simp only [nunatak.proof.diagonal_lanes_loop0.body, e, bind_tc_ok]; rfl) fun y h => ⟨h.1, ?_⟩
  · simp only [nunatak.proof.diagonal_lanes_loop0.body, e, bind_tc_ok]
    rw [lanes_val] at hy
    have := block_le (b := us.val.length) hy
    step as ⟨o, ho⟩
    have ho' : o.val = y.val * us.val.length := by simpa using ho
    step with zero as ⟨r, wr, er⟩
    step with row as ⟨r1, wr1, er1⟩
    step with sa as ⟨t, wt, et⟩
    step with mul as ⟨t1, wt1, et1⟩
    step with add as ⟨t2, wt2, et2⟩
    exact ⟨_, rfl, wt2, by rw [et2, et1, et, er1, er, ho', zero_add, range_eq_Ico]⟩
  · rw [h.2, eg, zero_add, lanes_val]
    simp only [laneForm, mul_sum]
    rw [sum_comm, show Ico (0#usize).val 16 = range 16 from (range_eq_Ico 16).symm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun y _ => by ring
theorem pair_lanes_spec (us : Slice F) (v : Slice B) (a : Slice F) (i j n : Usize) (hu : i.val + n.val ≤ us.val.length)
    (hu' : j.val + n.val ≤ us.val.length) (hv : v.val.length = 16 * us.val.length) (ha : a.val.length = 16) (wu : Wf R us.val)
    (wv : SWf R v.val) (wa : Wf R a.val) : nunatak.proof.pair_lanes fi us v a i j n ⦃ x => R.wf x ∧ R.val x =
      ∑ e ∈ range n.val, (rd R us.val (i.val + e) + rd R us.val (j.val + e)) *
        (laneForm R v.val a.val us.val.length (i.val + e) + laneForm R v.val a.val us.val.length (j.val + e)) ⦄ := by
  have zero := L.zero; have add := L.add; have mul := L.mul; have scale := L.scale; have sadd := L.sadd
  have sa := @slice_at F B R; have ta := @table_at F B R
  have row (o : Usize) (x : F) (ho : o.val + us.val.length ≤ v.val.length) (wx : R.wf x) :
      nunatak.proof.pair_lanes_loop0_loop0 fi ⟨0#usize, n⟩ us v i j o x ⦃ y => R.wf y ∧ R.val y = R.val x +
        ∑ e ∈ Ico (0#usize).val n.val, (rd R us.val (i.val + e) + rd R us.val (j.val + e)) *
          R.φ (tab R v.val (o.val + (i.val + e)) + tab R v.val (o.val + (j.val + e))) ⦄ := by
    unfold nunatak.proof.pair_lanes_loop0_loop0
    refine sum_loop _ _ _ n x (by simp) wx (fun k it it' y _ hk e wy => ?_) fun it it' y e => by
      simp only [nunatak.proof.pair_lanes_loop0_loop0.body, e, bind_tc_ok]; rfl
    simp only [nunatak.proof.pair_lanes_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    step with sa as ⟨t, wt, et⟩
    step as ⟨p', hp'⟩
    step with sa as ⟨t1, wt1, et1⟩
    step with add as ⟨t2, wt2, et2⟩
    step as ⟨q, hq⟩
    step as ⟨q', hq'⟩
    step with ta as ⟨t3, wt3, et3⟩
    step as ⟨r, hr⟩
    step as ⟨r', hr'⟩
    step with ta as ⟨t4, wt4, et4⟩
    step with sadd as ⟨t5, wt5, et5⟩
    step with scale as ⟨t6, wt6, et6⟩
    step with add as ⟨t7, wt7, et7⟩
    exact ⟨_, rfl, wt7, by rw [et7, et6, et5, et4, et3, et2, et, et1, hp, hp', hq', hq, hr', hr, Nat.add_assoc, Nat.add_assoc]⟩
  unfold nunatak.proof.pair_lanes nunatak.proof.pair_lanes_loop0
  step with zero as ⟨g, wg, eg⟩
  refine spec_mono (sum_loop _ (fun y => rd R a.val y * ∑ e ∈ range n.val, (rd R us.val (i.val + e) + rd R us.val (j.val + e)) *
    R.φ (tab R v.val (y * us.val.length + (i.val + e)) + tab R v.val (y * us.val.length + (j.val + e)))) _ _ g (by simp) wg
    (fun y it it' x _ hy e wx => ?_) fun it it' y e => by
      simp only [nunatak.proof.pair_lanes_loop0.body, e, bind_tc_ok]; rfl) fun y h => ⟨h.1, ?_⟩
  · simp only [nunatak.proof.pair_lanes_loop0.body, e, bind_tc_ok]
    rw [lanes_val] at hy
    have := block_le (b := us.val.length) hy
    step as ⟨o, ho⟩
    have ho' : o.val = y.val * us.val.length := by simpa using ho
    step with zero as ⟨r, wr, er⟩
    step with row as ⟨r1, wr1, er1⟩
    step with sa as ⟨t, wt, et⟩
    step with mul as ⟨t1, wt1, et1⟩
    step with add as ⟨t2, wt2, et2⟩
    exact ⟨_, rfl, wt2, by rw [et2, et1, et, er1, er, ho', zero_add, range_eq_Ico]⟩
  · rw [h.2, eg, zero_add, lanes_val]
    simp only [laneForm, ← sum_add_distrib, mul_sum, map_add]
    rw [sum_comm, show Ico (0#usize).val 16 = range 16 from (range_eq_Ico 16).symm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun y _ => by ring
omit L in
theorem pair_less {E : Type} [Field E] (U V : ℕ → E) (b k k' : ℕ) :
    ∑ e ∈ range b, (U (k * b + e) + U (k' * b + e)) * (V (k * b + e) + V (k' * b + e)) - blockDot U V b k k - blockDot U V b k' k' =
      blockDot U V b k k' + blockDot U V b k' k := by
  simp only [blockDot, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by ring

theorem middle_values_spec (us vs : Slice F) (l : Usize) (b : ℕ) (pos : 0 < l.val) (hl : l.val ≤ 64)
    (hu : us.val.length = l.val * b) (hv : vs.val.length = l.val * b) (wu : Wf R us.val) (wv : Wf R vs.val) :
    nunatak.proof.middle_values fi us vs l ⦃ r => Held R r.val (2 * l.val - 1) fun j => ∑ e ∈ range b,
      takeAt R.nd 1 l.val (block (rd R us.val) b e) (R.nd (j + 1)) *
        takeAt R.nd 1 l.val (block (rd R vs.val) b e) (R.nd (j + 1)) ⦄ := by
  have sub := L.sub; have va := @vec_get F B R; have inner := inner_spec L; have sums := inner_of_sums_spec L
  have zeros := zeros_spec L; have wipe := wipe_spec L
  have nodes (d s : Slice F) := node_values_spec L d s (rd R us.val) (rd R vs.val) l.val b pos hl
  have diag (n : Usize) (en : n.val = b) :
      nunatak.proof.middle_values_loop0 fi ⟨0#usize, l⟩ us vs n (alloc.vec.Vec.with_capacity F l) ⦃ r =>
        Held R r.val l.val fun k => blockDot (rd R us.val) (rd R vs.val) b k k ⦄ := by
    unfold nunatak.proof.middle_values_loop0
    refine index_loop _ (fun k (o : alloc.vec.Vec F) => Held R o.val k fun k => blockDot (rd R us.val) (rd R vs.val) b k k)
      _ _ _ _ (by simp) (.nil _) (fun k it it' o hk e h => ?_) fun it it' o e h => ?_
    all_goals simp only [nunatak.proof.middle_values_loop0.body, e, bind_tc_ok]
    swap; exact .ret ⟨_, rfl, h⟩
    have := block_le (b := b) hk
    have := h.1
    subst en
    step as ⟨i, hi⟩
    step as ⟨i', hi'⟩
    step with inner as ⟨t, wt, et⟩
    step as ⟨o', ho⟩
    exact ⟨_, rfl, ho ▸ h.concat wt (by rw [et, hi, hi']; rfl)⟩
  have pairs (n : Usize) (en : n.val = b) (d s : alloc.vec.Vec F)
      (hd : Held R d.val l.val fun k => blockDot (rd R us.val) (rd R vs.val) b k k) (hs : s.val.length = l.val * l.val)
      (ws : Wf R s.val) : nunatak.proof.middle_values_loop1 fi ⟨0#usize, l⟩ us vs l n d s ⦃ y =>
        y.val.length = l.val * l.val ∧ Wf R y.val ∧ ∀ k k', k < k' → k' < l.val → rd R y.val (k * l.val + k') =
          blockDot (rd R us.val) (rd R vs.val) b k k' + blockDot (rd R us.val) (rd R vs.val) b k' k ⦄ := by
    unfold nunatak.proof.middle_values_loop1
    refine pairs_loop _ _ l s hs ws (fun k it it' y hk e ly wy => ?_) fun it it' y e => by
      simp only [nunatak.proof.middle_values_loop1.body, e, bind_tc_ok]; rfl
    simp only [nunatak.proof.middle_values_loop1.body, e, bind_tc_ok]
    obtain ⟨ld, wd, ed⟩ := hd
    have := block_le (b := l.val) hk
    have := block_le (b := b) hk
    step as ⟨a, ha⟩
    have row : nunatak.proof.middle_values_loop1_loop0 fi ⟨a, l⟩ us vs l n d y k ⦃ z => z.val.length = y.val.length ∧
        Wf R z.val ∧ ∀ j, rd R z.val j = if k.val * l.val + a.val ≤ j ∧ j < k.val * l.val + l.val then
          (fun k' => blockDot (rd R us.val) (rd R vs.val) b k.val k' + blockDot (rd R us.val) (rd R vs.val) b k' k.val)
            (j - k.val * l.val) else rd R y.val j ⦄ := by
      unfold nunatak.proof.middle_values_loop1_loop0
      refine set_loop _ (fun k' => blockDot (rd R us.val) (rd R vs.val) b k.val k' + blockDot (rd R us.val) (rd R vs.val) b k' k.val)
        (k.val * l.val) a l y (by omega) (by omega) wy (fun k' it it' z _ hk' e lz wz _ => ?_) fun it it' y e => by
        simp only [nunatak.proof.middle_values_loop1_loop0.body, e, bind_tc_ok]; rfl
      simp only [nunatak.proof.middle_values_loop1_loop0.body, e, bind_tc_ok]
      have := block_le (b := b) hk'
      subst en
      step as ⟨i, hi⟩
      step as ⟨i', hi'⟩
      step with sums as ⟨t, wt, et⟩
      step with va as ⟨t1, wt1, et1⟩
      step with sub as ⟨t2, wt2, et2⟩
      step with va as ⟨t3, wt3, et3⟩
      step with sub as ⟨t4, wt4, et4⟩
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step with vec_put as ⟨_, back, hb⟩
      exact ⟨_, t4, rfl, by rw [hb, hq, hp], wt4, by rw [et4, et3, et2, et1, et, ed _ hk, ed _ hk', hi, hi', pair_less]⟩
    step with row as ⟨z, lz, wz, ez⟩
    exact ⟨_, rfl, lz, wz, fun j => by rw [ez, ha]⟩
  have : l.val * l.val ≤ 64 * 64 := Nat.mul_le_mul hl hl
  unfold nunatak.proof.middle_values
  step as ⟨n, hn⟩
  have en : n.val = b := by rw [hn, ← Nat.mul_div_cancel_left b pos, ← hu]; rfl
  step with diag as ⟨d, hd⟩
  step as ⟨m, hm⟩
  step with zeros as ⟨s, hs⟩
  replace pairs := pairs n en d s hd (hs.1.trans hm) hs.2.1
  step with pairs as ⟨s1, ls1, ws1, es1⟩
  replace nodes := nodes d.deref s1.deref (by rwa [deref_val]) (by rwa [deref_val]) (by rwa [deref_val]) (by rwa [deref_val])
  step with nodes as ⟨out, ho⟩
  step with wipe
  step with wipe
  exact ho
theorem middle_lanes_spec (us : Slice F) (v : Slice B) (a : Slice F) (l : Usize) (b : ℕ) (pos : 0 < l.val) (hl : l.val ≤ 64)
    (hu : us.val.length = l.val * b) (hv : v.val.length = 16 * (l.val * b)) (ha : a.val.length = 16) (wu : Wf R us.val)
    (wv : SWf R v.val) (wa : Wf R a.val) :
    nunatak.proof.middle_lanes fi us v a l ⦃ r => Held R r.val (2 * l.val - 1) fun j => ∑ e ∈ range b,
      takeAt R.nd 1 l.val (block (rd R us.val) b e) (R.nd (j + 1)) *
        takeAt R.nd 1 l.val (block (laneForm R v.val a.val (l.val * b)) b e) (R.nd (j + 1)) ⦄ := by
  generalize hW : laneForm R v.val a.val (l.val * b) = W
  have sub := L.sub; have va := @vec_get F B R; have inner := diagonal_lanes_spec L; have sums := pair_lanes_spec L
  have hv' : v.val.length = 16 * us.val.length := by rw [hv, hu]
  have zeros := zeros_spec L; have wipe := wipe_spec L
  have nodes (d s : Slice F) := node_values_spec L d s (rd R us.val) W l.val b pos hl
  have diag (n : Usize) (en : n.val = b) :
      nunatak.proof.middle_lanes_loop0 fi ⟨0#usize, l⟩ us v a n (alloc.vec.Vec.with_capacity F l) ⦃ r =>
        Held R r.val l.val fun k => blockDot (rd R us.val) W b k k ⦄ := by
    unfold nunatak.proof.middle_lanes_loop0
    refine index_loop _ (fun k (o : alloc.vec.Vec F) => Held R o.val k fun k => blockDot (rd R us.val) W b k k)
      _ _ _ _ (by simp) (.nil _) (fun k it it' o hk e h => ?_) fun it it' o e h => ?_
    all_goals simp only [nunatak.proof.middle_lanes_loop0.body, e, bind_tc_ok]
    swap; exact .ret ⟨_, rfl, h⟩
    have := block_le (b := b) hk
    have := h.1
    subst en
    step as ⟨i, hi⟩
    step with inner as ⟨t, wt, et⟩
    step as ⟨o', ho⟩
    exact ⟨_, rfl, ho ▸ h.concat wt (by rw [et, hi, hu, hW]; rfl)⟩
  have pairs (n : Usize) (en : n.val = b) (d s : alloc.vec.Vec F)
      (hd : Held R d.val l.val fun k => blockDot (rd R us.val) W b k k) (hs : s.val.length = l.val * l.val)
      (ws : Wf R s.val) : nunatak.proof.middle_lanes_loop1 fi ⟨0#usize, l⟩ us v a l n d s ⦃ y =>
        y.val.length = l.val * l.val ∧ Wf R y.val ∧ ∀ k k', k < k' → k' < l.val → rd R y.val (k * l.val + k') =
          blockDot (rd R us.val) W b k k' + blockDot (rd R us.val) W b k' k ⦄ := by
    unfold nunatak.proof.middle_lanes_loop1
    refine pairs_loop _ _ l s hs ws (fun k it it' y hk e ly wy => ?_) fun it it' y e => by
      simp only [nunatak.proof.middle_lanes_loop1.body, e, bind_tc_ok]; rfl
    simp only [nunatak.proof.middle_lanes_loop1.body, e, bind_tc_ok]
    obtain ⟨ld, wd, ed⟩ := hd
    have := block_le (b := l.val) hk
    have := block_le (b := b) hk
    step as ⟨a', ha'⟩
    have row : nunatak.proof.middle_lanes_loop1_loop0 fi ⟨a', l⟩ us v a l n d y k ⦃ z => z.val.length = y.val.length ∧
        Wf R z.val ∧ ∀ j, rd R z.val j = if k.val * l.val + a'.val ≤ j ∧ j < k.val * l.val + l.val then
          (fun k' => blockDot (rd R us.val) W b k.val k' + blockDot (rd R us.val) W b k' k.val)
            (j - k.val * l.val) else rd R y.val j ⦄ := by
      unfold nunatak.proof.middle_lanes_loop1_loop0
      refine set_loop _ (fun k' => blockDot (rd R us.val) W b k.val k' + blockDot (rd R us.val) W b k' k.val)
        (k.val * l.val) a' l y (by omega) (by omega) wy (fun k' it it' z _ hk' e lz wz _ => ?_) fun it it' y e => by
        simp only [nunatak.proof.middle_lanes_loop1_loop0.body, e, bind_tc_ok]; rfl
      simp only [nunatak.proof.middle_lanes_loop1_loop0.body, e, bind_tc_ok]
      have := block_le (b := b) hk'
      subst en
      step as ⟨i, hi⟩
      step as ⟨i', hi'⟩
      step with sums as ⟨t, wt, et⟩
      step with va as ⟨t1, wt1, et1⟩
      step with sub as ⟨t2, wt2, et2⟩
      step with va as ⟨t3, wt3, et3⟩
      step with sub as ⟨t4, wt4, et4⟩
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step with vec_put as ⟨_, back, hb⟩
      exact ⟨_, t4, rfl, by rw [hb, hq, hp], wt4, by rw [et4, et3, et2, et1, et, ed _ hk, ed _ hk', hi, hi', hu, hW, pair_less]⟩
    step with row as ⟨z, lz, wz, ez⟩
    exact ⟨_, rfl, lz, wz, fun j => by rw [ez, ha']⟩
  have : l.val * l.val ≤ 64 * 64 := Nat.mul_le_mul hl hl
  unfold nunatak.proof.middle_lanes
  step as ⟨n, hn⟩
  have en : n.val = b := by rw [hn, ← Nat.mul_div_cancel_left b pos, ← hu]; rfl
  step with diag as ⟨d, hd⟩
  step as ⟨m, hm⟩
  step with zeros as ⟨s, hs⟩
  replace pairs := pairs n en d s hd (hs.1.trans hm) hs.2.1
  step with pairs as ⟨s1, ls1, ws1, es1⟩
  replace nodes := nodes d.deref s1.deref (by rwa [deref_val]) (by rwa [deref_val]) (by rwa [deref_val]) (by rwa [deref_val])
  step with nodes as ⟨out, ho⟩
  step with wipe
  step with wipe
  exact ho
theorem fold_lanes_spec (v : Slice B) (a c : Slice F) (b : ℕ) (pos : 0 < c.val.length)
    (hv : v.val.length = 16 * (c.val.length * b)) (ha : a.val.length = 16) (wv : SWf R v.val) (wa : Wf R a.val)
    (wc : Wf R c.val) : nunatak.proof.fold_lanes fi v a c ⦃ r => Held R r.val b fun i =>
      ∑ k ∈ range c.val.length, rd R c.val k * laneForm R v.val a.val (c.val.length * b) (k * b + i) ⦄ := by
  have zero := L.zero; have add := L.add; have mul := L.mul; have scale := L.scale; have zeros := zeros_spec L
  have sa := @slice_at F B R; have ta := @table_at F B R; have va := @vec_get F B R; have wipe := wipe_spec L
  have clear (n : Usize) (w : alloc.vec.Vec F) (lw : w.val.length = n.val) (ww : Wf R w.val) :
      nunatak.proof.fold_lanes_loop0_loop0 fi ⟨0#usize, n⟩ w ⦃ y => Held R y.val n.val fun _ => 0 ⦄ := by
    unfold nunatak.proof.fold_lanes_loop0_loop0
    refine spec_mono (set_loop _ (fun _ => 0) 0 _ n w (by simp) (by omega) ww (fun i it it' y _ hi e ly wy _ => ?_)
      fun it it' y e => by simp only [nunatak.proof.fold_lanes_loop0_loop0.body, e, bind_tc_ok]; rfl)
      fun y h => ⟨h.1.trans lw, h.2.1, fun j hj => by rw [h.2.2, if_pos (by simpa using hj)]⟩
    simp only [nunatak.proof.fold_lanes_loop0_loop0.body, e, bind_tc_ok]
    step with zero as ⟨t, wt, et⟩
    step with vec_put as ⟨_, back, hb⟩
    exact ⟨_, t, rfl, by rw [hb, Nat.zero_add], wt, et⟩
  have scaled (n k o : Usize) (w : alloc.vec.Vec F) (U : ℕ → R.E) (hw : Held R w.val n.val U) (hk : k.val < c.val.length)
      (ho : o.val + n.val ≤ v.val.length) : nunatak.proof.fold_lanes_loop0_loop1_loop0 fi ⟨0#usize, n⟩ v c w k o ⦃ y =>
        Held R y.val n.val fun i => U i + rd R c.val k.val * R.φ (tab R v.val (o.val + i)) ⦄ := by
    obtain ⟨lw, ww, ew⟩ := hw
    unfold nunatak.proof.fold_lanes_loop0_loop1_loop0
    refine spec_mono (set_loop _ (fun i => U i + rd R c.val k.val * R.φ (tab R v.val (o.val + i))) 0 _ n w (by simp) (by omega) ww
      (fun i it it' y _ hi e ly wy ey => ?_)
      fun it it' y e => by simp only [nunatak.proof.fold_lanes_loop0_loop1_loop0.body, e, bind_tc_ok]; rfl)
      fun y h => ⟨h.1.trans lw, h.2.1, fun j hj => by rw [h.2.2, if_pos (by simpa using hj), Nat.sub_zero]⟩
    simp only [nunatak.proof.fold_lanes_loop0_loop1_loop0.body, e, bind_tc_ok]
    rw [Nat.zero_add] at ey
    step with va as ⟨t, wt, et⟩
    step with sa as ⟨t1, wt1, et1⟩
    step as ⟨p, hp⟩
    step with ta as ⟨t2, wt2, et2⟩
    step with scale as ⟨t3, wt3, et3⟩
    step with add as ⟨t4, wt4, et4⟩
    step with vec_put as ⟨_, back, hb⟩
    exact ⟨_, t4, rfl, by rw [hb, Nat.zero_add], wt4, by rw [et4, et3, et2, et1, et, ey, ew _ hi, hp]⟩
  have row (s l n y : Usize) (w : alloc.vec.Vec F) (es : s.val = c.val.length * b) (el : l.val = c.val.length) (en : n.val = b)
      (hy : y.val < 16) (hw : Held R w.val n.val fun _ => 0) :
      nunatak.proof.fold_lanes_loop0_loop1 fi ⟨0#usize, l⟩ v c s n w y ⦃ z => Held R z.val n.val fun i =>
        ∑ k ∈ range l.val, rd R c.val k * R.φ (tab R v.val (y.val * s.val + (k * b + i))) ⦄ := by
    unfold nunatak.proof.fold_lanes_loop0_loop1
    refine index_loop _ (fun m (z : alloc.vec.Vec F) => Held R z.val n.val fun i =>
      ∑ k ∈ range m, rd R c.val k * R.φ (tab R v.val (y.val * s.val + (k * b + i)))) _ _ _ _ (by simp) (by simpa using hw)
      (fun k it it' z hk e h => ?_) fun it it' z e h => ?_
    all_goals simp only [nunatak.proof.fold_lanes_loop0_loop1.body, e, bind_tc_ok]
    swap; exact .ret ⟨_, rfl, h⟩
    have := block_le (b := s.val) hy
    have := block_le (b := b) (el ▸ hk : k.val < c.val.length)
    rw [← es] at hv this
    subst en
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨o, ho⟩
    replace scaled := scaled n k o z _ h (by omega) (by omega)
    step with scaled as ⟨z', hz⟩
    exact ⟨_, rfl, hz.congr fun j _ => by rw [sum_range_succ, ho, hi, hi1, Nat.add_assoc]⟩
  have gather (n y : Usize) (out w : alloc.vec.Vec F) (U W : ℕ → R.E) (ho : Held R out.val n.val U) (hw : Held R w.val n.val W)
      (hy : y.val < 16) : nunatak.proof.fold_lanes_loop0_loop2 fi ⟨0#usize, n⟩ a out w y ⦃ z =>
        Held R z.val n.val fun i => U i + rd R a.val y.val * W i ⦄ := by
    obtain ⟨lo, wo, eo⟩ := ho
    obtain ⟨lw, ww, ew⟩ := hw
    unfold nunatak.proof.fold_lanes_loop0_loop2
    refine spec_mono (set_loop _ (fun i => U i + rd R a.val y.val * W i) 0 _ n out (by simp) (by omega) wo
      (fun i it it' z _ hi e lz wz ez => ?_)
      fun it it' y e => by simp only [nunatak.proof.fold_lanes_loop0_loop2.body, e, bind_tc_ok]; rfl)
      fun y h => ⟨h.1.trans lo, h.2.1, fun j hj => by rw [h.2.2, if_pos (by simpa using hj), Nat.sub_zero]⟩
    simp only [nunatak.proof.fold_lanes_loop0_loop2.body, e, bind_tc_ok]
    rw [Nat.zero_add] at ez
    step with va as ⟨t, wt, et⟩
    step with sa as ⟨t1, wt1, et1⟩
    step with va as ⟨t2, wt2, et2⟩
    step with mul as ⟨t3, wt3, et3⟩
    step with add as ⟨t4, wt4, et4⟩
    step with vec_put as ⟨_, back, hb⟩
    exact ⟨_, t4, rfl, by rw [hb, Nat.zero_add], wt4, by rw [et4, et3, et2, et1, et, ez, eo _ hi, ew _ hi]⟩
  unfold nunatak.proof.fold_lanes
  have lanes := lanes_val
  step as ⟨s, hs⟩
  have es : s.val = c.val.length * b := by
    rw [hs, lanes, ← Nat.mul_div_cancel_left (c.val.length * b) (show 0 < 16 by omega), ← hv]; rfl
  step as ⟨n, hn⟩
  have en : n.val = b := by rw [hn, es]; exact Nat.mul_div_cancel_left b pos
  step with zeros as ⟨out, ho⟩
  step with zeros as ⟨w, hw⟩
  have all : nunatak.proof.fold_lanes_loop0 fi ⟨0#usize, nunatak.params.LANES⟩ v a c s c.len n out w ⦃ z _ =>
      Held R z.val n.val fun i => ∑ y ∈ range 16, rd R a.val y *
        ∑ k ∈ range c.val.length, rd R c.val k * R.φ (tab R v.val (y * s.val + (k * b + i))) ⦄ := by
    unfold nunatak.proof.fold_lanes_loop0
    refine index_loop _ (fun m (z : alloc.vec.Vec F × alloc.vec.Vec F) => z.2.val.length = n.val ∧ Wf R z.2.val ∧
      Held R z.1.val n.val fun i => ∑ y ∈ range m, rd R a.val y *
        ∑ k ∈ range c.val.length, rd R c.val k * R.φ (tab R v.val (y * s.val + (k * b + i)))) _ _ _ (out, w) (by simp)
      ⟨hw.1, hw.2.1, by simpa using ho⟩ (fun y it it' ⟨z, x⟩ hy e ⟨lx, wx, h⟩ => ?_) fun it it' ⟨z, x⟩ e ⟨_, _, h⟩ => ?_
    all_goals simp only [nunatak.proof.fold_lanes_loop0.body, e, bind_tc_ok]
    swap; exact .ret ⟨_, rfl, lanes ▸ h⟩
    replace clear := clear n x lx wx
    step with clear as ⟨w1, h1⟩
    replace row := row s c.len n y w1 es (by simp) en (lanes ▸ hy) h1
    step with row as ⟨w2, h2⟩
    replace gather := gather n y z w2 _ _ h h2 (lanes ▸ hy)
    step with gather as ⟨z', h3⟩
    exact ⟨_, rfl, h2.1, h2.2.1, h3.congr fun j _ => by rw [sum_range_succ]; rfl⟩
  step with all as ⟨z, x, hz⟩
  step with wipe
  rw [en] at hz
  refine hz.congr fun i _ => ?_
  simp only [laneForm, mul_sum, es]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun y _ => by ring

end Refine.Nunatak.Check
