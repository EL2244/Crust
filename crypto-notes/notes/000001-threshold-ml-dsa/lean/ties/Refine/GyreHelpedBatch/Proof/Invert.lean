import Refine.GyreHelpedBatch.Proof.Roots
import Refine.GyreHelpedBatch.Proof.Dot
/-! # The inverse of a matrix by Gauss and Jordan -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

/-- The vectors `a` hold `n` rows of `w` values. -/
def IsMat (a : List (alloc.vec.Vec U32)) (n w : ℕ) (A : ℕ → ℕ → Fq) : Prop :=
  a.length = n ∧ ∀ r < n, a[r]!.val.length = w ∧ ∀ j < w, Is a[r]!.val[j]! (A r j)
theorem IsMat.congr {a n w A B} (h : IsMat a n w A) (e : ∀ r < n, ∀ j < w, A r j = B r j) : IsMat a n w B :=
  ⟨h.1, fun r hr => ⟨(h.2 r hr).1, fun j hj => e r hr j hj ▸ (h.2 r hr).2 j hj⟩⟩
/-- One cell changes. -/
theorem IsMat.set {a : alloc.vec.Vec (alloc.vec.Vec U32)} {n w A} (h : IsMat a.val n w A) (r j : Usize) (hr : r.val < n) (hj : j.val < w)
    {y x} (hy : Is y x) : IsMat (a.set r (alloc.vec.Vec.set a.val[r.val]! j y)).val n w fun r' j' => if r' = r.val ∧ j' = j.val then x else A r' j' := by
  refine ⟨by simp [h.1], fun r' hr' => ?_⟩
  rw [alloc.vec.Vec.set_val_eq, get_set (h.1 ▸ hr)]
  split
  · rename_i c
    subst c
    refine ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact (h.2 _ hr).1, fun j' hj' => ?_⟩
    rw [alloc.vec.Vec.set_val_eq, get_set ((h.2 _ hr).1 ▸ hj)]
    split
    · rename_i c; simpa [c] using hy
    · rename_i c; simpa [c] using (h.2 _ hr).2 j' hj'
  · rename_i c
    exact ⟨(h.2 _ hr').1, fun j' hj' => by simpa [c] using (h.2 _ hr').2 j' hj'⟩

/-! ## The elimination on values -/

/-- The first `c` columns are those of the unit matrix, the left block is the right block times `S`, and it has no kernel. -/
structure Reduced (n c : ℕ) (S A : ℕ → ℕ → Fq) : Prop where
  unit : ∀ r < n, ∀ j < c, A r j = if r = j then 1 else 0
  times : ∀ r < n, ∀ j < n, A r j = ∑ k ∈ range n, A r (n + k) * S k j
  free : ∀ v : ℕ → Fq, (∀ r < n, ∑ j ∈ range n, A r j * v j = 0) → ∀ j < n, v j = 0
theorem Reduced.pivot {n c S A} (h : Reduced n c S A) (hc : c < n) : ∃ r, c ≤ r ∧ r < n ∧ A r c ≠ 0 := by
  by_contra hn
  push Not at hn
  refine one_ne_zero (α := Fq) ?_
  have := h.free (fun j => if j = c then 1 else if j < c then -A j c else 0) (fun r hr => ?_) c hc
  · simpa using this
  have e : ∀ j ∈ range n, (A r j * if j = c then 1 else if j < c then -A j c else 0) =
      (if j = c then A r c else 0) + if j = r then (if r < c then -A r c else 0) else 0 := fun j _ => by
    by_cases h1 : j = c
    · subst h1; by_cases h2 : j = r <;> simp [h2]
    · by_cases h2 : j < c
      · rw [h.unit r hr j h2]
        by_cases h3 : r = j
        · subst h3; simp [h1, h2]
        · simp [h1, h3, Ne.symm h3]
      · by_cases h3 : j = r
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  rw [sum_congr rfl e, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_range.2 hc), if_pos (mem_range.2 hr)]
  split
  · ring
  · rw [hn r (by omega) hr, add_zero]
/-- Rows `c` and `p` change places. -/
def swapped (c p : ℕ) (A : ℕ → ℕ → Fq) : ℕ → ℕ → Fq := fun r => if r = c then A p else if r = p then A c else A r
def scaled (c : ℕ) (A : ℕ → ℕ → Fq) : ℕ → ℕ → Fq := fun r j => if r = c then A c j * (A c c)⁻¹ else A r j
def cleared (c : ℕ) (A : ℕ → ℕ → Fq) : ℕ → ℕ → Fq := fun r j => if r = c then A c j else A r j - A r c * A c j
theorem Reduced.swap {n c p S A} (h : Reduced n c S A) (hc : c < n) (hp : c ≤ p) (hp' : p < n) : Reduced n c S (swapped c p A) := by
  refine ⟨fun r hr j hj => ?_, fun r hr j hj => ?_, fun v hv => h.free v fun r hr => ?_⟩
  · unfold swapped
    split_ifs with h1 h2 h3 h4 h5 <;> first | omega | (rw [h.unit _ (by omega) j hj]; split_ifs <;> first | rfl | omega)
  · unfold swapped
    split_ifs <;> exact h.times _ (by omega) j hj
  · by_cases h1 : r = c
    · have := hv p hp'
      unfold swapped at this
      by_cases h2 : p = c
      · simpa [h1, h2] using this
      · simpa [h1, h2] using this
    · by_cases h2 : r = p
      · simpa [swapped, h2] using hv c hc
      · simpa [swapped, h1, h2] using hv r hr
theorem Reduced.scale {n c S A} (h : Reduced n c S A) (hc : c < n) (h0 : A c c ≠ 0) : Reduced n c S (scaled c A) := by
  refine ⟨fun r hr j hj => ?_, fun r hr j hj => ?_, fun v hv => h.free v fun r hr => ?_⟩
  · unfold scaled
    split
    · rename_i e; rw [h.unit c hc j hj, if_neg (by omega), if_neg (by omega), zero_mul]
    · exact h.unit r hr j hj
  · unfold scaled
    split
    · rw [h.times c hc j hj, sum_mul]; exact sum_congr rfl fun k _ => by ring
    · exact h.times r hr j hj
  · have := hv r hr
    unfold scaled at this
    split at this
    · rename_i e
      rw [e, ← mul_eq_zero_iff_right (inv_ne_zero h0), sum_mul, ← this]
      exact sum_congr rfl fun k _ => by ring
    · exact this
theorem Reduced.clear {n c S A} (h : Reduced n c S A) (hc : c < n) (h1 : A c c = 1) : Reduced n (c + 1) S (cleared c A) := by
  refine ⟨fun r hr j hj => ?_, fun r hr j hj => ?_, fun v hv => h.free v fun r hr => ?_⟩
  · unfold cleared
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · split
      · rename_i e; rw [e]; exact h.unit c hc j hj
      · rw [h.unit c hc j hj, if_neg (by omega), mul_zero, sub_zero]; exact h.unit r hr j hj
    · split
      · exact h1
      · rw [h1, mul_one, sub_self]
  · unfold cleared
    split
    · exact h.times c hc j hj
    · rw [h.times c hc j hj, h.times r hr j hj, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  · have e := hv c hc
    have := hv r hr
    simp only [cleared, if_true] at this e
    split at this
    · rename_i c'; rwa [c']
    · have e' : ∑ j ∈ range n, A r j * v j = ∑ j ∈ range n, (A r j - A r c * A c j) * v j + A r c * ∑ j ∈ range n, A c j * v j := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
      rw [e', this, e, mul_zero, add_zero]

/-! ## The loops -/

variable {a : alloc.vec.Vec (alloc.vec.Vec U32)} {w : ℕ} {A : ℕ → ℕ → Fq}
theorem pivot_spec (n c : Usize) (h : IsMat a.val n.val w A) (hc : c.val < n.val) (hw : c.val < w)
    (ex : ∃ r, c.val ≤ r ∧ r < n.val ∧ A r c.val ≠ 0) :
    pack.invert_loop1_loop0 ⟨c, n⟩ n a c n ⦃ p => c.val ≤ p.val ∧ p.val < n.val ∧ A p.val c.val ≠ 0 ⦄ := by
  have zero : Is 0#u32 0 := rfl
  unfold pack.invert_loop1_loop0
  refine index_loop _ (fun k (p : Usize) => c.val ≤ k ∧ ((p = n ∧ ∀ r, c.val ≤ r → r < k → A r c.val = 0) ∨
    (c.val ≤ p.val ∧ p.val < n.val ∧ A p.val c.val ≠ 0))) _ _ _ _ hc.le ⟨le_rfl, .inl ⟨rfl, fun r h1 h2 => by omega⟩⟩ ?_ ?_
  · rintro r it it' p hr e ⟨h0, hp⟩
    simp only [pack.invert_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    split
    · rename_i c'
      have hp := hp.resolve_right fun h => by rw [c'] at h; omega
      have := h.1
      step with vec_get as ⟨v, hv⟩
      have hl := (h.2 _ hr).1
      rw [← hv] at hl
      step with vec_get as ⟨x, hx⟩
      have hx' : Is x (A r.val c.val) := by rw [hx, hv]; exact (h.2 _ hr).2 _ hw
      split
      · rename_i c''
        exact ⟨_, rfl, by omega, .inr ⟨h0, hr, fun e => by simp [(Is.eq_iff' hx' zero).2 e] at c''⟩⟩
      · rename_i c''
        refine ⟨_, rfl, by omega, .inl ⟨hp.1, fun r' h1 h2 => ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
        · exact hp.2 r' h1 h2
        · exact (Is.eq_iff' hx' zero).1 (UScalar.eq_of_val_eq (by simpa using c''))
    · rename_i c'
      exact ⟨_, rfl, by omega, .inr (hp.resolve_left fun h => c' h.1)⟩
  · rintro it it' p e ⟨-, hp⟩
    simp only [pack.invert_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    obtain ⟨r, h1, h2, h3⟩ := ex
    exact ⟨_, rfl, hp.resolve_left fun h => h3 (h.2 r h1 h2)⟩
theorem scale_row {n : ℕ} (c w' : Usize) (h : IsMat a.val n w'.val A) (hc : c.val < n) {s x} (hs : Is s x) :
    pack.invert_loop1_loop1 ⟨0#usize, w'⟩ a c s ⦃ b => IsMat b.val n w'.val fun r j => if r = c.val then A c.val j * x else A r j ⦄ := by
  unfold pack.invert_loop1_loop1
  refine index_loop _ (fun k (b : alloc.vec.Vec _) => IsMat b.val n w'.val fun r j => if r = c.val ∧ j < k then A c.val j * x else A r j)
    _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro j it it' b hj e hb
    simp only [pack.invert_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index]
    have := hb.1
    step with vec_get as ⟨v, hv⟩
    have hl := (hb.2 _ hc).1
    rw [← hv] at hl
    step with vec_get as ⟨y, hy⟩
    have hy' : Is y (A c.val j.val) := by rw [hy, hv]; simpa using (hb.2 _ hc).2 _ hj
    step with mul_is hy' hs as ⟨m, hm⟩
    step as ⟨v1, bk, hv1, hbk⟩
    have hv1' : v1 = b.val[c.val]! := by rw [hv1, getElem!_pos]
    have hl1 : v1.val.length = w'.val := by rw [hv1', ← hv, hl]
    step as ⟨_, bk1, _, hbk1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hbk, hbk1, hv1']
    refine (hb.set c j hc hj hm).congr fun r _ k _ => ?_
    by_cases h1 : r = c.val <;> by_cases h2 : k = j.val <;> simp [h1, h2]
    congr 1; simp; omega
  · rintro it it' b e hb
    simp only [pack.invert_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, hb.congr fun r _ j hj => by simp [hj]⟩
theorem clear_row {n : ℕ} (c r w' : Usize) (h : IsMat a.val n w'.val A) (hc : c.val < n) (hr : r.val < n) (ne : r.val ≠ c.val) {f x}
    (hf : Is f x) : pack.invert_loop1_loop2_loop0 ⟨0#usize, w'⟩ a c r f ⦃ b =>
      IsMat b.val n w'.val fun r' j => if r' = r.val then A r.val j - x * A c.val j else A r' j ⦄ := by
  unfold pack.invert_loop1_loop2_loop0
  refine index_loop _ (fun k (b : alloc.vec.Vec _) => IsMat b.val n w'.val fun r' j =>
    if r' = r.val ∧ j < k then A r.val j - x * A c.val j else A r' j) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro j it it' b hj e hb
    simp only [pack.invert_loop1_loop2_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index]
    have := hb.1
    step with vec_get as ⟨v, hv⟩
    have hl := (hb.2 _ hr).1
    rw [← hv] at hl
    step with vec_get as ⟨y, hy⟩
    have hy' : Is y (A r.val j.val) := by rw [hy, hv]; simpa using (hb.2 _ hr).2 _ hj
    step with vec_get as ⟨u, hu⟩
    have hl' := (hb.2 _ hc).1
    rw [← hu] at hl'
    step with vec_get as ⟨z, hz⟩
    have hz' : Is z (A c.val j.val) := by rw [hz, hu]; simpa [ne.symm] using (hb.2 _ hc).2 _ hj
    step with mul_is hf hz' as ⟨m, hm⟩
    step with sub_is hy' hm as ⟨d, hd⟩
    step as ⟨v1, bk, hv1, hbk⟩
    have hv1' : v1 = b.val[r.val]! := by rw [hv1, getElem!_pos]
    have hl1 : v1.val.length = w'.val := by rw [hv1', ← hv, hl]
    step as ⟨_, bk1, _, hbk1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hbk, hbk1, hv1']
    refine (hb.set r j hr hj hd).congr fun r' _ k _ => ?_
    by_cases h1 : r' = r.val <;> by_cases h2 : k = j.val <;> simp [h1, h2]
    congr 1; simp; omega
  · rintro it it' b e hb
    simp only [pack.invert_loop1_loop2_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, hb.congr fun r _ j hj => by simp [hj]⟩
theorem clear_rows [Wide] (n c : Usize) (hn : n.val ≤ 1024) (h : IsMat a.val n.val (2 * n.val) A) (hc : c.val < n.val) :
    pack.invert_loop1_loop2 ⟨0#usize, n⟩ n a c ⦃ b => IsMat b.val n.val (2 * n.val) (cleared c.val A) ⦄ := by
  have := Wide.max
  have zero : Is 0#u32 0 := rfl
  unfold pack.invert_loop1_loop2
  refine index_loop _ (fun k (b : alloc.vec.Vec _) => IsMat b.val n.val (2 * n.val) fun r j =>
    if r < k then cleared c.val A r j else A r j) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro r it it' b hr e hb
    simp only [pack.invert_loop1_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    have hbl := hb.1
    split
    · rename_i ne
      have ne : r.val ≠ c.val := by simpa using ne
      step with vec_get as ⟨v, hv⟩
      have hl := (hb.2 _ hr).1
      rw [← hv] at hl
      step with vec_get as ⟨y, hy⟩
      have hy' : Is y (A r.val c.val) := by rw [hy, hv]; simpa using (hb.2 _ hr).2 _ (show c.val < 2 * n.val by omega)
      split
      · step with vec_get as ⟨v1, hv1⟩
        rw [← hv] at hv1
        subst hv1
        step with vec_get as ⟨f, hf⟩
        rw [← hy] at hf
        subst hf
        step as ⟨w', hw'⟩
        have hw' : w'.val = 2 * n.val := by simpa using hw'
        step with clear_row c r w' (hw' ▸ hb) hc hr ne hy' as ⟨b', hb'⟩
        refine ⟨_, rfl, (hw' ▸ hb').congr fun r' _ j _ => ?_⟩
        by_cases h1 : r' = r.val
        · simp [h1, cleared, ne]
        · simp only [h1, if_false]
          congr 1; simp; omega
      · rename_i c'
        have z : A r.val c.val = 0 := (Is.eq_iff' hy' zero).1 (UScalar.eq_of_val_eq (by simpa using c'))
        refine ⟨_, rfl, hb.congr fun r' _ j _ => ?_⟩
        by_cases h1 : r' = r.val
        · simp [h1, cleared, ne, z]
        · congr 1; simp; omega
    · rename_i ne
      have ne : r.val = c.val := by simpa using ne
      refine ⟨_, rfl, hb.congr fun r' _ j _ => ?_⟩
      by_cases h1 : r' = r.val
      · simp [h1, cleared, ne]
      · congr 1; simp; omega
  · rintro it it' b e hb
    simp only [pack.invert_loop1_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, hb.congr fun r hr j _ => by simp [hr]⟩
theorem clone_words' (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨s, e, h⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem to_vec_words' (s : Slice U32) : alloc.slice.Slice.to_vec core.clone.CloneU32 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := WP.spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s fun _ _ => rfl)
  simp [e]

/-- On a matrix with no kernel, `invert` gives a left inverse. -/
theorem invert_spec [Wide] {n : ℕ} {S : ℕ → ℕ → Fq} (m : Slice (alloc.vec.Vec U32)) (hn : n ≤ 1024) (h : IsMat m.val n n S)
    (free : ∀ v : ℕ → Fq, (∀ r < n, ∑ j ∈ range n, S r j * v j = 0) → ∀ j < n, v j = 0) :
    pack.invert m ⦃ o => ∃ inv B, o = some inv ∧ IsMat inv.val n n B ∧
      ∀ r < n, ∀ j < n, ∑ k ∈ range n, B r k * S k j = if r = j then 1 else 0 ⦄ := by
  have := Wide.max
  have hl : m.len.val = n := by simpa using h.1
  unfold pack.invert pack.invert_loop0
  let A : ℕ → ℕ → Fq := fun r j => if j < n then S r j else if r + n = j then 1 else 0
  refine WP.spec_bind (push_loop _ (fun r (row : alloc.vec.Vec U32) => row.val.length = 2 * n ∧ ∀ j < 2 * n, Is row.val[j]! (A r j))
    _ _ rfl ?_ ?_) fun a ha => ?_
  · intro r it it' x hr e hx
    rw [hl] at hr
    simp only [pack.invert_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have := h.1
    step with slice_get as ⟨v, hv⟩
    obtain ⟨h1, h2⟩ := h.2 _ hr
    rw [← hv] at h1 h2
    simp only [clone_words', bind_tc_ok]
    have : pack.invert_loop0_loop0 ⟨0#usize, m.len⟩ r v ⦃ row => row.val.length = 2 * n ∧ ∀ j < 2 * n, Is row.val[j]! (A r.val j) ⦄ := by
      unfold pack.invert_loop0_loop0
      refine index_loop _ (fun k (row : alloc.vec.Vec U32) => row.val.length = n + k ∧ ∀ j < n + k, Is row.val[j]! (A r.val j)) _ _ _ _
        (by simp) ⟨h1, fun j hj => by simpa [A, show j < n from hj] using h2 j hj⟩ ?_ ?_
      · rintro j it it' row hj e ⟨k1, k2⟩
        rw [hl] at hj
        have keep (y : U32) (hy : Is y (A r.val (n + j.val))) : ∀ i < n + (j.val + 1), Is (row.val ++ [y])[i]! (A r.val i) := fun i hi => by
          by_cases c : i < n + j.val
          · rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos _ i (by omega)]
            exact k2 i c
          · obtain rfl : i = row.val.length := by omega
            rw [getElem!_pos _ _ (by simp), List.getElem_concat_length rfl, k1]
            exact hy
        simp only [pack.invert_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        split
        · rename_i c
          step as ⟨w, hw⟩
          exact ⟨_, rfl, by simp [hw, k1]; omega, hw ▸ keep _ (by simp only [A]; rw [if_neg (by omega), if_pos (by rw [c]; omega)]; rfl)⟩
        · rename_i c
          have c : r.val ≠ j.val := fun h => c (UScalar.eq_of_val_eq h)
          step as ⟨w, hw⟩
          exact ⟨_, rfl, by simp [hw, k1]; omega, hw ▸ keep _ (by simp only [A]; rw [if_neg (by omega), if_neg (by omega)]; rfl)⟩
      · rintro it it' row e hrow
        simp only [pack.invert_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        exact ⟨_, rfl, by rwa [hl, ← two_mul] at hrow⟩
    step with this as ⟨row, k1, k2⟩
    step as ⟨x', hx'⟩
    exact ⟨row, x', k1, k2, hx', rfl⟩
  · intro it it' v e
    simp [pack.invert_loop0.body, e]
  rw [hl] at ha
  have start : Reduced n 0 S A := by
    refine ⟨fun _ _ j hj => by omega, fun r hr j hj => ?_, fun v hv => free v fun r hr => ?_⟩
    · have : ∀ k ∈ range n, A r (n + k) * S k j = if k = r then S r j else 0 := fun k _ => by
        simp only [A]; rw [if_neg (by omega)]
        by_cases c : k = r
        · rw [if_pos (by omega), if_pos c, c, one_mul]
        · rw [if_neg (by omega), if_neg c, zero_mul]
      rw [sum_congr rfl this, sum_ite_eq', if_pos (mem_range.2 hr)]
      exact if_pos hj
    · rw [← hv r hr]
      exact sum_congr rfl fun j hj => by simp only [A]; rw [if_pos (mem_range.1 hj)]
  unfold pack.invert_loop1
  refine WP.spec_bind (index_loop _ (fun c (x : alloc.vec.Vec _ × Bool) => x.2 = false ∧ ∃ B, IsMat x.1.val n (2 * n) B ∧ Reduced n c S B)
    (fun x => x.2 = false ∧ ∃ B, IsMat x.1.val n (2 * n) B ∧ Reduced n n S B) _ _ _ (by simp) ⟨rfl, A, ha, start⟩ ?_ ?_) ?_
  · rintro c it it' ⟨b, sg⟩ hc e ⟨rfl, B, hB, hR⟩
    dsimp only at hB
    have hc' : c.val < n := hl ▸ hc
    simp only [pack.invert_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step with pivot_spec m.len c (hl ▸ hB) hc (by omega) (hl ▸ hR.pivot hc') as ⟨p, p1, p2, p3⟩
    rw [if_neg (fun h => by rw [h] at p2; omega)]
    rw [hl] at p2
    simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
    have hbl : b.slice.length = n := hB.1
    step as ⟨s1, s1l, s1c, s1p, s1o⟩
    have h1 : IsMat (⟨s1⟩ : alloc.vec.Vec _).val n (2 * n) (swapped c.val p.val B) := by
      show IsMat s1.val n (2 * n) _
      refine ⟨s1l.trans hbl, fun r hr => ?_⟩
      unfold swapped
      split_ifs with c1 c2
      · rw [c1, s1c]; exact hB.2 _ p2
      · rw [c2, s1p]; exact hB.2 _ hc'
      · rw [s1o r c1 c2]; exact hB.2 _ hr
    have := h1.1
    step with vec_get as ⟨v, hv⟩
    have hvl := (h1.2 _ hc').1
    rw [← hv] at hvl
    step with vec_get as ⟨y, hy⟩
    have hy' : Is y (swapped c.val p.val B c.val c.val) := by rw [hy, hv]; exact (h1.2 _ hc').2 _ (by omega)
    step with inverse_is hy' as ⟨sc, hsc⟩
    step as ⟨w', hw'⟩
    have hw' : w'.val = 2 * n := by simpa [hl] using hw'
    step with scale_row c w' (hw' ▸ h1) hc' hsc as ⟨a2, h2⟩
    rw [hw'] at h2
    step with clear_rows m.len c (hl ▸ hn) (hl ▸ h2) hc as ⟨a3, h3⟩
    have ne : swapped c.val p.val B c.val c.val ≠ 0 := by simpa [swapped] using p3
    exact ⟨_, rfl, rfl, _, hl ▸ h3, ((hR.swap hc' p1 p2).scale hc' ne).clear hc' (by simp [scaled, ne])⟩
  · rintro it it' ⟨b, sg⟩ e hb
    simp only [pack.invert_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, hl ▸ hb⟩
  rintro ⟨b, sg⟩ ⟨rfl, B, hB, hR⟩
  dsimp only at hB
  simp only [Std.uncurry_apply_pair, Bool.false_eq_true, if_false]
  unfold pack.invert_loop2
  refine WP.spec_bind (push_loop _ (fun r (row : alloc.vec.Vec U32) => row.val.length = n ∧ ∀ j < n, Is row.val[j]! (B r (n + j)))
    _ _ rfl ?_ ?_) fun o ho => ?_
  · intro r it it' x hr e hx
    rw [hl] at hr
    simp only [pack.invert_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    have := hB.1
    step with vec_get as ⟨v, hv⟩
    obtain ⟨h1, h2⟩ := hB.2 _ hr
    rw [← hv] at h1 h2
    step as ⟨s, hs, _⟩
    step with to_vec_words' as ⟨u, hu⟩
    step as ⟨x', hx'⟩
    refine ⟨u, x', by simp [hu, hs, h1, hl]; omega, fun j hj => ?_, hx', rfl⟩
    have := h2 (n + j) (by omega)
    rw [getElem!_pos _ _ (by omega)] at this
    rw [hu, hs, getElem!_pos _ _ (by simp [h1, hl]; omega)]
    simpa [hl] using this
  · intro it it' v e
    simp [pack.invert_loop2.body, e]
  · rw [hl] at ho
    exact (WP.spec_ok _).2 ⟨o, fun r k => B r (n + k), rfl, ho, fun r hr j hj => (hR.times r hr j hj).symm.trans (hR.unit r hr j hj)⟩
end Refine.GyreHelpedBatch
