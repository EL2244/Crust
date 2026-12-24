import Refine.Nunatak.Proof.Check.Basis
/-! # Loops that add up, loops that write, and the values of a middle level -/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Refine.Mldsa Finset
open _root_.Nunatak.Engine.Check (rel width blocks count offset vecAt IsNode lag ext takeAt block least before)

variable {F B : Type} {fi : nunatak.field.Field F B} {R : Reading F B}

/-- A loop on a..b that adds g i at turn i. -/
theorem sum_loop (body : Span × F → Result (ControlFlow (Span × F) F)) (g : ℕ → R.E) (a b : Usize) (x : F) (hab : a.val ≤ b.val)
    (w : R.wf x) (hs : ∀ (i : Usize) it it' y, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → R.wf y →
      body (it, y) ⦃ r => ∃ y', r = .cont (it', y') ∧ R.wf y' ∧ R.val y' = R.val y + g i.val ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (.done y)) :
    loop body (⟨a, b⟩, x) ⦃ y => R.wf y ∧ R.val y = R.val x + ∑ i ∈ Ico a.val b.val, g i ⦄ := by
  refine index_loop _ (fun k y => a.val ≤ k ∧ R.wf y ∧ R.val y = R.val x + ∑ i ∈ Ico a.val k, g i) _ a b x hab
    ⟨le_rfl, w, by simp⟩ (fun i it it' y hi e ⟨h, wy, ey⟩ => ?_) fun it it' y e ⟨_, h⟩ => ?_
  · refine spec_mono (hs i it it' y h hi e wy) ?_
    rintro _ ⟨y', rfl, w', e'⟩
    exact ⟨_, rfl, by omega, w', by rw [e', ey, sum_Ico_succ_top h, add_assoc]⟩
  · rw [hd it it' y e]; exact .ret ⟨_, rfl, h⟩
/-- A loop on a..b that writes f i at place o + i at turn i. -/
theorem set_loop (body : Span × alloc.vec.Vec F → Result (ControlFlow (Span × alloc.vec.Vec F) (alloc.vec.Vec F)))
    (f : ℕ → R.E) (o : ℕ) (a b : Usize) (v : alloc.vec.Vec F) (hab : a.val ≤ b.val) (top : o + b.val ≤ v.val.length)
    (w : Wf R v.val) (hs : ∀ (i : Usize) it it' (y : alloc.vec.Vec F), a.val ≤ i.val → i.val < b.val →
      nextOf it = ok (some i, it') → y.val.length = v.val.length → Wf R y.val → rd R y.val (o + i.val) = rd R v.val (o + i.val) →
      body (it, y) ⦃ r => ∃ y' x, r = .cont (it', y') ∧ y'.val = y.val.set (o + i.val) x ∧ R.wf x ∧ R.val x = f i.val ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (.done y)) :
    loop body (⟨a, b⟩, v) ⦃ y => y.val.length = v.val.length ∧ Wf R y.val ∧
      ∀ j, rd R y.val j = if o + a.val ≤ j ∧ j < o + b.val then f (j - o) else rd R v.val j ⦄ := by
  refine index_loop _ (fun k (y : alloc.vec.Vec F) => a.val ≤ k ∧ y.val.length = v.val.length ∧ Wf R y.val ∧
    ∀ j, rd R y.val j = if o + a.val ≤ j ∧ j < o + k then f (j - o) else rd R v.val j) _ a b v hab
    ⟨le_rfl, rfl, w, fun j => by rw [if_neg (by omega)]⟩ (fun i it it' y hi e ⟨h, l, wy, ey⟩ => ?_) fun it it' y e ⟨_, h⟩ => ?_
  · refine spec_mono (hs i it it' y h hi e l wy (by rw [ey, if_neg (by omega)])) ?_
    rintro _ ⟨y', x, rfl, s, wx, ex⟩
    refine ⟨_, rfl, by omega, by simp [s, l], s ▸ wy.set wx _, fun j => ?_⟩
    rw [s, rd_set (by omega), ey]
    by_cases c : j = o + i.val
    · rw [if_pos c, if_pos (by omega), ex, c, Nat.add_sub_cancel_left]
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · rw [hd it it' y e]; exact .ret ⟨_, rfl, h⟩
theorem vec_put (v : alloc.vec.Vec F) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ _ back => ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, _, hb⟩
  simp [hb]
theorem block_le {k l b : ℕ} (h : k < l) : k * b + b ≤ l * b := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h

/-- The inner product of block k of U and block k' of V. -/
def blockDot {E : Type} [Field E] (U V : ℕ → E) (b k k' : ℕ) : E := ∑ e ∈ range b, U (k * b + e) * V (k' * b + e)
theorem pairs_sum {E : Type} [Field E] (c : ℕ → E) (M : ℕ → ℕ → E) (l : ℕ) :
    ∑ k ∈ range l, (c k * c k * M k k + c k * ∑ k' ∈ Ico (k + 1) l, c k' * (M k k' + M k' k)) =
      ∑ k ∈ range l, ∑ k' ∈ range l, c k * c k' * M k k' := by
  induction l with
  | zero => simp
  | succ l ih =>
    have e (k : ℕ) (h : k ∈ range l) : c k * c k * M k k + c k * ∑ k' ∈ Ico (k + 1) (l + 1), c k' * (M k k' + M k' k) =
        (c k * c k * M k k + c k * ∑ k' ∈ Ico (k + 1) l, c k' * (M k k' + M k' k)) + (c k * c l * M k l + c l * c k * M l k) := by
      rw [sum_Ico_succ_top (by simpa using h)]; ring
    rw [sum_range_succ, sum_congr rfl e, sum_add_distrib, ih, sum_add_distrib]
    simp only [sum_range_succ, sum_add_distrib, Ico_self, sum_empty]
    ring
theorem takeAt_block {E : Type} [Field E] (nd : ℕ → E) (l b e : ℕ) (U : ℕ → E) (z : E) :
    takeAt nd 1 l (block U b e) z = ∑ k ∈ range l, lag nd 1 l (k + 1) z * U (k * b + e) := by
  rw [takeAt, Nunatak.Engine.Check.sum_Icc_one]; rfl
theorem takeAt_pairs {E : Type} [Field E] (nd : ℕ → E) (l b : ℕ) (U V : ℕ → E) (z : E) :
    ∑ e ∈ range b, takeAt nd 1 l (block U b e) z * takeAt nd 1 l (block V b e) z =
      ∑ k ∈ range l, ∑ k' ∈ range l, lag nd 1 l (k + 1) z * lag nd 1 l (k' + 1) z * blockDot U V b k k' := by
  simp only [takeAt_block, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k' _ => ?_
  rw [blockDot, mul_sum]
  exact sum_congr rfl fun e _ => by ring

variable (L : Laws fi R)
include L
theorem combine_spec (d s c : Slice F) (hl : d.val.length ≤ 64) (hs : s.val.length = d.val.length * d.val.length)
    (hc : c.val.length = d.val.length) (wd : Wf R d.val) (ws : Wf R s.val) (wc : Wf R c.val) :
    nunatak.proof.combine fi d s c ⦃ x => R.wf x ∧ R.val x = ∑ k ∈ range d.val.length, (rd R c.val k * rd R c.val k * rd R d.val k +
      rd R c.val k * ∑ k' ∈ Ico (k + 1) d.val.length, rd R c.val k' * rd R s.val (k * d.val.length + k')) ⦄ := by
  have zero := L.zero; have add := L.add; have mul := L.mul; have sa := @slice_at F B R
  have row (a l k : Usize) (x : F) (el : l.val = d.val.length) (hk : k.val < l.val) (ha : a.val ≤ l.val) (wx : R.wf x) :
      nunatak.proof.combine_loop0_loop0 fi ⟨a, l⟩ s c l k x ⦃ y => R.wf y ∧
        R.val y = R.val x + ∑ k' ∈ Ico a.val l.val, rd R c.val k' * rd R s.val (k.val * l.val + k') ⦄ := by
    unfold nunatak.proof.combine_loop0_loop0
    refine sum_loop _ _ a l x ha wx (fun i it it' y _ hi e wy => ?_) fun it it' y e => by
      simp only [nunatak.proof.combine_loop0_loop0.body, e, bind_tc_ok]; rfl
    simp only [nunatak.proof.combine_loop0_loop0.body, e, bind_tc_ok]
    have := block_le (b := l.val) hk
    rw [← el] at hs
    step with sa as ⟨t, wt, et⟩
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    step with sa as ⟨t1, wt1, et1⟩
    step with mul as ⟨t2, wt2, et2⟩
    step with add as ⟨t3, wt3, et3⟩
    exact ⟨_, rfl, wt3, by rw [et3, et2, et, et1, hj', hj]⟩
  unfold nunatak.proof.combine nunatak.proof.combine_loop0
  step with zero as ⟨g, wg, eg⟩
  refine spec_mono (sum_loop _ (fun k => rd R c.val k * rd R c.val k * rd R d.val k +
      rd R c.val k * ∑ k' ∈ Ico (k + 1) d.val.length, rd R c.val k' * rd R s.val (k * d.val.length + k')) _ _ g (by simp) wg
    (fun i it it' y _ hi e wy => ?_) fun it it' y e => by
      simp only [nunatak.proof.combine_loop0.body, e, bind_tc_ok]; rfl) fun y h => ⟨h.1, by simpa [eg] using h.2⟩
  simp only [nunatak.proof.combine_loop0.body, e, bind_tc_ok]
  have hi' : i.val < d.val.length := by simpa using hi
  step with sa as ⟨t, wt, et⟩
  step with sa as ⟨t1, wt1, et1⟩
  step with mul as ⟨t2, wt2, et2⟩
  step with sa as ⟨t3, wt3, et3⟩
  step with mul as ⟨t4, wt4, et4⟩
  step with add as ⟨g1, wg1, eg1⟩
  step with zero as ⟨r, wr, er⟩
  step as ⟨j, hj⟩
  step with row as ⟨r1, wr1, er1⟩
  step with sa as ⟨t5, wt5, et5⟩
  step with mul as ⟨t6, wt6, et6⟩
  step with add as ⟨g2, wg2, eg2⟩
  refine ⟨_, rfl, wg2, ?_⟩
  rw [eg2, eg1, et6, et5, er1, er, et4, et3, et2, et1, et, hj, Slice.len_val, zero_add, add_assoc]
theorem node_values_spec (d s : Slice F) (U V : ℕ → R.E) (l b : ℕ) (pos : 0 < l) (hl : l ≤ 64)
    (hd : Held R d.val l fun k => blockDot U V b k k) (hs : s.val.length = l * l) (ws : Wf R s.val)
    (es : ∀ k k', k < k' → k' < l → rd R s.val (k * l + k') = blockDot U V b k k' + blockDot U V b k' k) :
    nunatak.proof.node_values fi d s ⦃ r => Held R r.val (2 * l - 1) fun j => ∑ e ∈ range b,
      takeAt R.nd 1 l (block U b e) (R.nd (j + 1)) * takeAt R.nd 1 l (block V b e) (R.nd (j + 1)) ⦄ := by
  have node := L.node; have sa := @slice_at F B R; have basis := basis_spec L; have combine := combine_spec L
  obtain ⟨rfl, wd, ed⟩ := hd
  unfold nunatak.proof.node_values nunatak.proof.node_values_loop
  step as ⟨i, hi⟩
  step as ⟨i1, _⟩
  step as ⟨i2, hi2⟩
  have e2 : i2.val = 2 * d.val.length := by simpa using hi2
  refine index_loop _ (fun k (o : alloc.vec.Vec F) => 1 ≤ k ∧ Held R o.val (k - 1) fun j => ∑ e ∈ range b,
      takeAt R.nd 1 d.val.length (block U b e) (R.nd (j + 1)) * takeAt R.nd 1 d.val.length (block V b e) (R.nd (j + 1)))
    _ _ _ _ (by simp; omega) ⟨le_rfl, .nil _⟩ (fun j it it' o hj e ⟨h1, h⟩ => ?_) fun it it' o e ⟨_, h⟩ => ?_
  · simp only [nunatak.proof.node_values_loop.body, e, bind_tc_ok]
    have := h.1
    have s1 : j.val + 1 - 1 = j.val - 1 + 1 := by omega
    have s2 : j.val - 1 + 1 = j.val := by omega
    change WP.spec (ite _ _ _) _
    split
    · rename_i c
      have c' : j.val ≤ d.val.length := by simpa using c
      step as ⟨k, hk⟩
      step with sa as ⟨t, wt, et⟩
      step as ⟨o', ho⟩
      refine ⟨_, rfl, by omega, ?_⟩
      rw [ho, s1]
      refine h.concat wt ?_
      have inj := Nunatak.Engine.Check.injOn_Icc L.nodes (a := 1) (b := d.val.length) (by omega)
      have mem : j.val ∈ Icc 1 d.val.length := by simp; omega
      simp only [s2, Nunatak.Engine.Check.takeAt_node _ _ _ _ inj mem]
      rw [et, hk, ed _ (by omega)]; rfl
    · rename_i c
      have c' : d.val.length < j.val := by simpa using c
      step as ⟨k, hk⟩
      step as ⟨k1, hk1⟩
      have ek : k.val = d.val.length := by rw [hk]; scalar_tac
      have ek1 : k1.val = j.val := by rw [hk1]; scalar_tac
      step with node as ⟨t, wt, et⟩
      step with basis as ⟨v, hv⟩
      obtain ⟨lv, wv, ev⟩ := hv
      have lv' : (alloc.vec.Vec.deref v).val.length = d.val.length := by rw [deref_val, lv]; omega
      have wv' : Wf R (alloc.vec.Vec.deref v).val := by rwa [deref_val]
      clear basis
      step with combine as ⟨t1, wt1, et1⟩
      step as ⟨o', ho⟩
      refine ⟨_, rfl, by omega, ?_⟩
      rw [ho, s1]
      refine h.concat wt1 ?_
      rw [et1, s2, takeAt_pairs, ← pairs_sum]
      have ev' (x : ℕ) (hx : x < d.val.length) : rd R v.val x = lag R.nd 1 d.val.length (x + 1) (R.nd j.val) := by
        rw [ev x (by omega), et, ek, ek1, Nat.add_comm x 1]
      refine sum_congr rfl fun x hx => ?_
      rw [deref_val, ev' x (mem_range.1 hx), ed x (mem_range.1 hx)]
      congr 2
      exact sum_congr rfl fun y hy => by rw [ev' y (mem_Ico.1 hy).2, es x y (mem_Ico.1 hy).1 (mem_Ico.1 hy).2]
  · simp only [nunatak.proof.node_values_loop.body, e, bind_tc_ok]
    exact .ret ⟨_, rfl, e2 ▸ h⟩

end Refine.Nunatak.Check
