import Refine.RimeStamped.Proof.NarrowPivot
/-! # narrow.rs: the matrix G at a root -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Narrow
attribute [local instance] plainForm
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime
open Common hiding fixed
def at32 (v : List I32) (j : ℕ) : ℤ := (v[j]!).val
theorem abs_mul_le {x y B C : ℤ} (hx : |x| ≤ B) (hy : |y| ≤ C) : |x * y| ≤ B * C := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
theorem dot_spec (a b : Slice I32) {m : ℕ} (hm : m ≤ 48) (ha : a.val.length = m) (hb : b.val.length = m)
    (sa : ∀ j, |at32 a.val j| ≤ 2 ^ 24) (sb : ∀ j, |at32 b.val j| ≤ 2 ^ 24) :
    narrow.dot a b ⦃ r => r.val = ∑ j ∈ range m, at32 a.val j * at32 b.val j ∧ |r.val| ≤ 2 ^ 54 ⦄ := by
  unfold narrow.dot narrow.dot_loop
  have len : a.len.val = m := by simp [ha]
  refine index_loop _ (fun c (r : I64) => r.val = ∑ j ∈ range c, at32 a.val j * at32 b.val j ∧ |r.val| ≤ c * 2 ^ 48) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    unfold narrow.dot_loop.body
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok, lift]
    refine spec_bind (slice_index a i (by omega)) fun x hx => spec_bind (slice_index b i (by omega)) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have cast (z : I32) : (IScalar.cast .I64 z).val = z.val := by scalar_tac
    have p := abs_mul_le (sa i.val) (sb i.val)
    have e : (core.num.I64.wrapping_add r (core.num.I64.wrapping_mul (IScalar.cast .I64 x) (IScalar.cast .I64 y))).val =
        r.val + at32 a.val i.val * at32 b.val i.val := by
      rw [core.num.I64.wrapping_add_val_eq, core.num.I64.wrapping_mul_val_eq, cast, cast, hx, hy]
      change (r.val + (at32 a.val i.val * at32 b.val i.val).bmod (2 ^ 64)).bmod (2 ^ 64) = _
      generalize at32 a.val i.val * at32 b.val i.val = z at p
      rw [abs_le] at p h2
      rw [Int.bmod_eq_of_le (n := z) (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
    rw [e, sum_range_succ, ← h1]
    rw [abs_le] at *
    push_cast
    exact ⟨rfl, by omega, by omega⟩
  · rintro it it' r e ⟨h1, h2⟩
    unfold narrow.dot_loop.body
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, len ▸ h1, by omega⟩
/-- Line i of a list of k lines of m values. -/
theorem line_spec (m i : Usize) {k : ℕ} (hk : k ≤ 33) (hm : m.val ≤ 48) (hi : i.val < k) (v : Slice I32) (hv : v.val.length = k * m.val)
    (sv : ∀ j, |at32 v.val j| ≤ 2 ^ 24) {β : Type} {f : Slice I32 → Result β} {post : β → Prop}
    (h : ∀ s : Slice I32, s.val.length = m.val → (∀ j, |at32 s.val j| ≤ 2 ^ 24) → (∀ j < m.val, at32 s.val j = at32 v.val (m.val * i.val + j)) → f s ⦃ post ⦄) :
    (do let a ← m * i; let b ← i + 1#usize; let c ← m * b
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice I32) v ⟨a, c⟩; f s) ⦃ post ⦄ := by
  have := usize_big
  have : m.val * (i.val + 1) ≤ 48 * 33 := Nat.mul_le_mul hm (by omega)
  have : m.val * (i.val + 1) ≤ k * m.val := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hi
  have : m.val * (i.val + 1) = m.val * i.val + m.val := rfl
  refine spec_bind (Usize.mul_spec (by scalar_tac)) fun a ha => spec_bind (Usize.add_spec (by scalar_tac)) fun b hb => ?_
  have hb : b.val = i.val + 1 := hb
  refine spec_bind (Usize.mul_spec (by rw [hb]; scalar_tac)) fun c hc => ?_
  rw [hb] at hc
  step as ⟨s, hs, ls⟩
  have get (j) (hj : j < m.val) : at32 s.val j = at32 v.val (m.val * i.val + j) := by
    simp only [at32, hs, List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, ha]
    rw [if_pos (by omega)]
  refine h s (by scalar_tac) (fun j => ?_) get
  by_cases c : j < m.val
  · rw [get j c]; exact sv _
  · rw [at32, getElem!_neg _ _ (by scalar_tac)]; decide
variable (k m : Usize) (hk : k.val ≤ 33) (hm : m.val ≤ 48) (lam : I64) {L : ℕ} (hL : lam.val = L) (h17 : L < 2 ^ 17) (x y : Slice I32)
  (lx : x.val.length = k.val * m.val) (ly : y.val.length = k.val * m.val) (sx : ∀ j, |at32 x.val j| ≤ 2 ^ 24) (sy : ∀ j, |at32 y.val j| ≤ 2 ^ 24)
/-- The entry (i, l) before the first pivot. -/
def Laid (L m i l : ℕ) (x y : List I32) (e : Entry) : Prop :=
  (e.val[0]!).val = ((if i = l then 2 ^ 28 * (L : ℤ) else 0) - ∑ j ∈ range m, (at32 x (m * i + j) * at32 x (m * l + j) +
    at32 y (m * i + j) * at32 y (m * l + j))) / 2 ^ 17 ∧
  (e.val[1]!).val = (∑ j ∈ range m, (at32 x (m * i + j) * at32 y (m * l + j) - at32 y (m * i + j) * at32 x (m * l + j))) / 2 ^ 17 ∧
  |(e.val[0]!).val| ≤ 2 ^ 40 ∧ |(e.val[1]!).val| ≤ 2 ^ 40
include hk hm hL h17 lx ly sx sy
theorem entry_spec (i l : Usize) (hi : i.val < k.val) (hl : l.val < k.val) : narrow.entry m lam x y i l ⦃ Laid L m.val i.val l.val x.val y.val ⦄ := by
  unfold narrow.entry
  refine line_spec m i hk hm hi x lx sx fun ri l1 s1 e1 => line_spec m i hk hm hi y ly sy fun ii l2 s2 e2 =>
    line_spec m l hk hm hl x lx sx fun rl l3 s3 e3 => line_spec m l hk hm hl y ly sy fun il l4 s4 e4 => ?_
  refine spec_bind (Pₘ := fun t : I64 => t.val = if i.val = l.val then 2 ^ 28 * (L : ℤ) else 0) ?_ fun top ht => ?_
  · split
    · refine spec_mono (shl lam _ 28 rfl (by decide) (by rw [hL, abs_of_nonneg (by omega)]; omega)) fun t ht => ?_
      rw [ht, hL, if_pos (by scalar_tac), mul_comm]
    · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)]; rfl)
  have tb : 0 ≤ top.val ∧ top.val ≤ 2 ^ 45 := by split at ht <;> omega
  refine spec_bind (dot_spec ri rl hm l1 l3 s1 s3) fun a ⟨ea, ba⟩ => ?_
  rw [abs_le] at ba
  refine spec_bind (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun u hu => spec_bind (dot_spec ii il hm l2 l4 s2 s4) fun b ⟨eb, bb⟩ => ?_
  rw [abs_le] at bb
  refine spec_bind (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun v hv => spec_bind (shr v _ 17 rfl (by decide)) fun r hr =>
    spec_bind (dot_spec ri il hm l1 l4 s1 s4) fun c ⟨ec, bc⟩ => spec_bind (dot_spec ii rl hm l2 l3 s2 s3) fun d ⟨ed, bd⟩ => ?_
  rw [abs_le] at bc bd
  refine spec_bind (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun w hw => spec_bind (shr w _ 17 rfl (by decide)) fun s hs => (spec_ok _).2 ?_
  have sum {p q : Slice I32} {P Q : ℕ → ℤ} (a : ∀ j < m.val, at32 p.val j = P j) (b : ∀ j < m.val, at32 q.val j = Q j) :
      ∑ j ∈ range m.val, at32 p.val j * at32 q.val j = ∑ j ∈ range m.val, P j * Q j :=
    sum_congr rfl fun j hj => by rw [a j (mem_range.1 hj), b j (mem_range.1 hj)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show r.val = _; rw [hr, hv, hu, ht, ea, eb, sum e1 e3, sum e2 e4, sum_add_distrib, sub_sub]
  · show s.val = _; rw [hs, hw, ec, ed, sum e1 e4, sum e2 e3, sum_sub_distrib]
  · show |r.val| ≤ _; rw [abs_le]; omega
  · show |s.val| ≤ _; rw [abs_le]; omega
theorem gram_spec : narrow.gram k m lam x y ⦃ t => t.val.length = k.val * k.val ∧
    ∀ i l, i ≤ l → l < k.val → Laid L m.val i l x.val y.val t.val[k.val * i + l]! ⦄ := by
  unfold narrow.gram narrow.gram_loop
  have := usize_big
  have : k.val * k.val ≤ 33 * 33 := Nat.mul_le_mul hk hk
  refine spec_bind (Usize.mul_spec (by scalar_tac)) fun n hn => spec_bind (alloc.vec.from_elem_spec _ _ _ (by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 (Array.repeat 2#usize 0#i64) fun _ _ => rfl); exact e)) fun t ⟨_, lt⟩ => ?_
  refine index_loop _ (fun c (r : alloc.vec.Vec Entry) => r.val.length = k.val * k.val ∧
    ∀ i l, i < c → i ≤ l → l < k.val → Laid L m.val i l x.val y.val r.val[k.val * i + l]!) _ _ _ _ (by simp) ⟨by scalar_tac, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨len, was⟩
    unfold narrow.gram_loop.body narrow.lay_line narrow.lay_line_loop
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (index_loop _ (fun c (s : Slice Entry) => i.val ≤ c ∧ s.val.length = k.val * k.val ∧ ∀ i' l, i' ≤ l → l < k.val →
      (i' < i.val ∨ i' = i.val ∧ l < c) → Laid L m.val i' l x.val y.val s.val[k.val * i' + l]!) (fun s : Slice Entry => s.val.length = k.val * k.val ∧
      ∀ i' l, i' < i.val + 1 → i' ≤ l → l < k.val → Laid L m.val i' l x.val y.val s.val[k.val * i' + l]!) _ _ _ hi.le
      ⟨le_rfl, len, fun i' l a b c => was i' l (by omega) a b⟩ ?_ ?_) fun s hs => (spec_ok _).2 ⟨_, rfl, hs⟩
    · rintro l it it' s hl e ⟨h0, len, was⟩
      unfold narrow.lay_line_loop.body
      dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok]
      refine spec_bind (entry_spec k m hk hm lam hL h17 x y lx ly sx sy i l hi hl) fun a ha => at_spec k i l hk hi hl.le fun j hj => ?_
      have inj : j.val < s.val.length := by rw [hj, len]; exact place hi hl
      refine spec_bind (Slice.update_spec _ _ _ inj) fun s' hs' => (spec_ok _).2 ⟨_, rfl, by omega, by simp [hs', len], fun i' l' a b c => ?_⟩
      rw [hs', Slice.set_val_eq, get_set _ _ _ _ inj]
      split
      · obtain ⟨rfl, rfl⟩ := place_inj b hl (‹_ = j.val›.trans hj); exact ha
      · exact was i' l' a b (by rename_i q; by_contra r; exact q (by rw [hj, show i' = i.val by omega, show l' = l.val by omega]))
    · rintro it it' s e ⟨-, len, was⟩
      unfold narrow.lay_line_loop.body
      dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, len, fun i' l a b c => was i' l b c (by omega)⟩
  · rintro it it' r e ⟨len, was⟩
    unfold narrow.gram_loop.body
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, len, fun i l a b => was i l (by omega) a b⟩
/-- The pivots on G give the model's test at the values w. -/
theorem test_spec (w : Fin k.val → Fin m.val → ℤ × ℤ) (hw : ∀ i j, w i j = (at32 x.val (m.val * i + j), at32 y.val (m.val * i + j))) :
    (do let v ← narrow.gram k m lam x y; let (s, _) ← lift (alloc.vec.Vec.deref_mut v); let (b, _) ← narrow.pivots k lam s; ok b)
      ⦃ r => r = narrowAt L w ⦄ := by
  refine spec_bind (gram_spec k m hk hm lam hL h17 x y lx ly sx sy) fun t ⟨len, laid⟩ => ?_
  simp only [bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (pivots_spec k hk _ lam hL h17 ⟨len, fun i l a => ?_, fun i l a b => ?_, fun i a => ?_⟩) fun r hr => (spec_ok _).2 hr
  · obtain ⟨a, b, -⟩ := laid i l a l.2
    simp only [hw, Fin.ext_iff, Fin.sum_univ_eq_sum_range (fun j => at32 x.val (m.val * i + j) * at32 x.val (m.val * l + j) +
      at32 y.val (m.val * i + j) * at32 y.val (m.val * l + j)), Fin.sum_univ_eq_sum_range (fun j => at32 x.val (m.val * i + j) *
      at32 y.val (m.val * l + j) - at32 y.val (m.val * i + j) * at32 x.val (m.val * l + j))]
    exact ⟨a, fun _ => b⟩
  · simp only [Nat.cast_zero, zero_mul, add_zero]; exact (laid i l a b).2.2
  · have := (laid i i le_rfl a).1
    have s : 0 ≤ ∑ j ∈ range m.val, (at32 x.val (m.val * i + j) * at32 x.val (m.val * i + j) + at32 y.val (m.val * i + j) * at32 y.val (m.val * i + j)) :=
      sum_nonneg fun _ _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    rw [if_pos rfl] at this
    exact this.trans_le (by omega)
end Rime.Mldsa87.StampedTie.Narrow
