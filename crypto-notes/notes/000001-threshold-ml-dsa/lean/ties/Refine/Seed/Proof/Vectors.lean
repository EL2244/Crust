import Refine.Seed.Proof.Arith
import Rust.Std.Spec

/-! # Vectors: sums, differences, weighted sums, the Hankel product and Lagrange's weights -/

namespace Refine.Seed.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow varve Refine.Seed Rust Finset

/-- A loop that writes place i of a slice at turn i, reading only what stood there at the start. -/
theorem slice_fill {T : Type} [Inhabited T] (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T)))
    (P : ℕ → T → Prop) (s : Slice T)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < s.length → nextOf it = ok (some i, it') → x.length = s.length →
      x.val[i.val]! = s.val[i.val]! → body (it, x) ⦃ r => ∃ v, P i.val v ∧ r = cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, s.len⟩, s) ⦃ r => r.length = s.length ∧ ∀ j < s.length, P j r.val[j]! ⦄ := by
  refine index_loop body (fun k x => x.length = s.length ∧ (∀ j < k, P j x.val[j]!) ∧ ∀ j, k ≤ j → x.val[j]! = s.val[j]!)
    _ _ _ s (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    have hi' : i.val < s.length := by simpa using hi
    refine spec_mono (hs i it it' x hi' e h0 (h2 _ le_rfl)) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hl : i.val < x.val.length := by have : x.val.length = s.length := h0; omega
    refine ⟨_, rfl, by simpa using h0, fun j hj => ?_, fun j hj => ?_⟩
    · by_cases c : j = i.val
      · subst c; simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using hv
      · have := h1 j (by omega)
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using this
    · have c : i.val ≠ j := by omega
      have := h2 j (by omega)
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne c] using this
  · rintro it it' x e ⟨h0, h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h0, fun j hj => h1 j (by simpa using hj)⟩

theorem getElem!_zipWith {α β γ : Type} [Inhabited α] [Inhabited β] [Inhabited γ] (f : α → β → γ) (A : List α) (B : List β)
    (j : ℕ) (hA : j < A.length) (hB : j < B.length) : (List.zipWith f A B)[j]! = f A[j]! B[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hA, List.getElem?_eq_getElem hB]

/-- Two lists of values agree if they agree at each place. -/
theorem fvs_eq (r : List U16) (l : List F) (hl : r.length = l.length) (h : ∀ j < r.length, fv r[j]! = l[j]!) :
    fvs r = l := by
  apply List.ext_getElem (by simp [fvs, hl])
  intro j h1 h2
  have hj : j < r.length := by simpa [fvs] using h1
  have := h j hj
  simp only [fvs, List.getElem_map]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2] at this
  simpa using this

theorem reduced_of (r : List U16) (h : ∀ j < r.length, r[j]!.val < 3329) : Reduced r := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have := h j hj
  rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this

@[step] theorem add_assign_spec (a b : Slice U16) (h : a.length ≤ b.length) :
    field.add_assign a b ⦃ r => Reduced r.val ∧ fvs r.val = List.zipWith (· + ·) (fvs a.val) (fvs b.val) ⦄ := by
  unfold field.add_assign
  step as ⟨b1, hb1, hb2⟩
  unfold field.add_assign_loop
  refine spec_mono (slice_fill _ (fun j v => v.val < 3329 ∧ fv v = fv a.val[j]! + fv b.val[j]!) a ?_ ?_) ?_
  · rintro i it it' x hi e hx0 hx1
    unfold field.add_assign_loop.body
    simp only [e, bind_tc_ok]
    step*
    have ha : i1 = (↑a : List U16)[i.val]! := by rw [i1_post, ← hx1]; simp_lists
    have hb : i3 = (↑b : List U16)[i.val]! := by rw [i3_post]; simp_lists [hb1]
    have h5 : i5.val = i1.val + i3.val := by
      rw [i5_post, core.num.U32.wrapping_add_val_eq, i2_post, i4_post]; simp; scalar_tac
    refine ⟨i6, ?_, ?_, by rw [s_post]⟩
    · rw [i6_post]; exact Nat.mod_lt _ (by norm_num)
    · simp only [fv, i6_post, ZMod.natCast_mod, h5, Nat.cast_add, ha, hb]
  · rintro it it' x e
    unfold field.add_assign_loop.body
    simp only [e, bind_tc_ok]
    step*
  · rintro r ⟨h0, h1⟩
    have hab : a.val.length ≤ b.val.length := h
    have hr : r.val.length = a.val.length := h0
    have hl : r.val.length = (List.zipWith (· + ·) (fvs a.val) (fvs b.val)).length := by
      simp [fvs]; omega
    refine ⟨reduced_of _ fun j hj => (h1 j (by simpa [h0] using hj)).1, fvs_eq _ _ hl fun j hj => ?_⟩
    have hj' : j < a.val.length := by omega
    rw [(h1 j hj').2, getElem!_zipWith _ _ _ _ (by simpa [fvs] using hj') (by simp [fvs]; omega)]
    simp [fvs, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj',
      List.getElem?_eq_getElem (show j < b.val.length by omega)]

@[step] theorem sub_assign_spec (a b : Slice U16) (h : a.length ≤ b.length) (hb : Reduced b.val) :
    field.sub_assign a b ⦃ r => Reduced r.val ∧ fvs r.val = List.zipWith (· - ·) (fvs a.val) (fvs b.val) ⦄ := by
  unfold field.sub_assign
  step as ⟨b1, hb1, hb2⟩
  unfold field.sub_assign_loop
  refine spec_mono (slice_fill _ (fun j v => v.val < 3329 ∧ fv v = fv a.val[j]! - fv b.val[j]!) a ?_ ?_) ?_
  · rintro i it it' x hi e hx0 hx1
    unfold field.sub_assign_loop.body
    simp only [e, bind_tc_ok]
    step*
    have ha : i1 = (↑a : List U16)[i.val]! := by rw [i1_post, ← hx1]; simp_lists
    have hbi : i4 = (↑b : List U16)[i.val]! := by rw [i4_post]; simp_lists [hb1]
    have hlt : i4.val < 3329 := by
      rw [hbi]; have hi' : i.val < b.val.length := by have : a.val.length ≤ b.val.length := h; have : i.val < a.val.length := hi; omega
      exact hb _ (by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi']; simp)
    have h6 : i6.val = i1.val + 3329 - i4.val := by
      rw [i6_post, core.num.U32.wrapping_sub_val_eq, i3_post, core.num.U32.wrapping_add_val_eq, i2_post, i5_post]
      simp [field.P]; scalar_tac
    refine ⟨i7, ?_, ?_, by rw [s_post]⟩
    · rw [i7_post]; exact Nat.mod_lt _ (by norm_num)
    · have hle : i4.val ≤ i1.val + 3329 := by omega
      show ((i7.val : ℕ) : F) = ((a.val[i.val]!).val : F) - ((b.val[i.val]!).val : F)
      rw [i7_post, ZMod.natCast_mod, h6, Nat.cast_sub hle, Nat.cast_add, ← ha, ← hbi, ZMod.natCast_self, add_zero]
  · rintro it it' x e
    unfold field.sub_assign_loop.body
    simp only [e, bind_tc_ok]
    step*
  · rintro r ⟨h0, h1⟩
    have hab : a.val.length ≤ b.val.length := h
    have hr : r.val.length = a.val.length := h0
    have hl : r.val.length = (List.zipWith (· - ·) (fvs a.val) (fvs b.val)).length := by
      simp [fvs]; omega
    refine ⟨reduced_of _ fun j hj => (h1 j (by simpa [h0] using hj)).1, fvs_eq _ _ hl fun j hj => ?_⟩
    have hj' : j < a.val.length := by omega
    rw [(h1 j hj').2, getElem!_zipWith _ _ _ _ (by simpa [fvs] using hj') (by simp [fvs]; omega)]
    simp [fvs, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj',
      List.getElem?_eq_getElem (show j < b.val.length by omega)]



@[step] theorem add_scaled_spec (sums : Slice U32) (w : U16) (row : Slice U16) (h : sums.length ≤ row.length) :
    field.add_scaled sums w row ⦃ r => r.length = sums.length ∧ ∀ j < sums.length,
      r.val[j]!.val = (sums.val[j]!.val + w.val * row.val[j]!.val) % 2 ^ 32 ⦄ := by
  unfold field.add_scaled
  step as ⟨row1, hr1, hr2⟩
  unfold field.add_scaled_loop
  refine spec_mono (slice_fill _ (fun j v => v.val = (sums.val[j]!.val + w.val * row.val[j]!.val) % 2 ^ 32) sums ?_ ?_) ?_
  · rintro i it it' x hi e hx0 hx1
    unfold field.add_scaled_loop.body
    simp only [e, bind_tc_ok]
    step*
    have ha : i1 = (↑sums : List U32)[i.val]! := by rw [i1_post, ← hx1]; simp_lists
    have hb : i3 = (↑row : List U16)[i.val]! := by rw [i3_post]; simp_lists [hr1]
    refine ⟨i6, ?_, by rw [s_post]⟩
    have hw : w.val < 2 ^ 16 := by scalar_tac
    have hr : i3.val < 2 ^ 16 := by scalar_tac
    have hm : w.val * i3.val < 2 ^ 32 := by
      calc w.val * i3.val ≤ (2 ^ 16 - 1) * (2 ^ 16 - 1) := Nat.mul_le_mul (by omega) (by omega)
        _ < 2 ^ 32 := by norm_num
    rw [i6_post, core.num.U32.wrapping_add_val_eq, i5_post, core.num.U32.wrapping_mul_val_eq, i2_post, i4_post, ← ha, ← hb]
    simp only [UScalar.cast_val_eq, UScalarTy.numBits, UScalar.size]
    rw [Nat.mod_eq_of_lt (show w.val < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show i3.val < 2 ^ 32 by omega), Nat.mod_eq_of_lt hm]
  · rintro it it' x e
    unfold field.add_scaled_loop.body
    simp only [e, bind_tc_ok]
    step*
  · rintro r ⟨h0, h1⟩
    exact ⟨h0, h1⟩

/-- One term of a weighted sum of rows, as a number. -/
def term (w : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (which : Slice Usize) (p k : ℕ) : ℕ :=
  w.val[k]!.val * (rows.val[which.val[k]!.val]!).val[p]!.val

theorem Reduced.at {l : List U16} (h : Reduced l) (k : ℕ) : l[k]!.val < 3329 := by
  by_cases hk : k < l.length
  · rw [getElem!_pos l k hk]; exact h _ (List.getElem_mem hk)
  · rw [getElem!_neg l k hk]; decide

theorem sum_le {f : ℕ → ℕ} {k b : ℕ} (h : ∀ j < k, f j ≤ b) : ∑ j ∈ range k, f j ≤ k * b := by
  simpa using Finset.sum_le_card_nsmul (range k) f b fun j hj => h j (mem_range.1 hj)

theorem zeros_at {ty : UScalarTy} (N : Usize) (z : UScalar ty) (hz : z.val = 0) (i : ℕ) (hi : i < N.val) :
    (Array.repeat N z).val[i]!.val = 0 := by
  rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate, hz]

theorem combine_sums (w : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (which : Slice Usize) (s d n : Usize)
    (hn : n.val ≤ field.BLOCK.val) (hk : which.length ≤ 387) (hw : which.length ≤ w.length) (hwr : Reduced w.val)
    (hsd : s.val + d.val + n.val ≤ Usize.max)
    (hrow : ∀ k < which.length, which.val[k]!.val < rows.length ∧
      s.val + d.val + n.val ≤ (rows.val[which.val[k]!.val]!).length ∧
      ∀ i < n.val, (rows.val[which.val[k]!.val]!).val[s.val + d.val + i]!.val < 3329) :
    field.combine_loop0_loop0 ⟨0#usize, which.len⟩ w rows which s d n (Array.repeat _ 0#u32)
      ⦃ r => ∀ i < n.val, r.val[i]!.val = ∑ k ∈ range which.length, term w rows which (s.val + d.val + i) k ⦄ := by
  unfold field.BLOCK at hn
  simp at hn
  unfold field.combine_loop0_loop0
  refine index_loop _ (fun k (x : Std.Array U32 _) => ∀ i < n.val,
      x.val[i]!.val = ∑ k' ∈ range k, term w rows which (s.val + d.val + i) k') _ _ _ _ (by simp) ?_ ?_ ?_
  · intro i hi
    rw [zeros_at _ _ rfl i (by scalar_tac)]; rfl
  · rintro k it it' x hkl e hx
    unfold field.combine_loop0_loop0.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < which.length := by simpa using hkl
    obtain ⟨r0, r1, r2⟩ := hrow k.val hk'
    step as ⟨s1, back, h1, h2, h3⟩
    step as ⟨a, ha⟩
    have ea : a = w.val[k.val]! := by rw [ha]; simp_lists
    step as ⟨b, hb⟩
    have eb : b = which.val[k.val]! := by rw [hb]; simp_lists
    rw [← eb] at r0 r1 r2
    step as ⟨v, hv⟩
    have ev : v = rows.val[b.val]! := by rw [hv]; simp_lists
    rw [← ev] at r1 r2
    step as ⟨i2, hi2⟩
    step as ⟨s2, hs2, hs3⟩
    have hle : s1.length ≤ s2.length := by rw [h2, hs3, hi2]; omega
    step as ⟨s3, hs4, hs5⟩
    refine ⟨_, rfl, fun i hi => ?_⟩
    have hxl : n.val ≤ x.val.length := by simpa using hn
    have e1 : (back s3).val[i]! = s3.val[i]! := by rw [h3]; simp_lists
    have e2 : s1.val[i]! = x.val[i]! := by rw [h1]; simp_lists
    have e3 : s2.val[i]! = v.val[s.val + d.val + i]! := by rw [hs2, hi2]; simp_lists
    have b1 : ∑ k' ∈ range (k.val + 1), term w rows which (s.val + d.val + i) k' ≤ (k.val + 1) * (3328 * 3328) :=
      sum_le fun j hj => by
        have := (hrow j (by omega)).2.2 i hi
        have := Reduced.at hwr j
        exact Nat.mul_le_mul (by omega) (by omega)
    rw [e1, hs5 i (by omega), e2, e3, hx i hi]
    have e4 : a.val * v.val[s.val + d.val + i]!.val = term w rows which (s.val + d.val + i) k.val := by
      rw [term, ← ea, ← eb, ← ev]
    rw [e4, ← sum_range_succ]
    exact Nat.mod_eq_of_lt (by omega)
  · rintro it it' x e hx
    unfold field.combine_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step*

theorem combine_push (out : alloc.vec.Vec U16) (sums : Std.Array U32 _) (n : Usize) (hn : n.val ≤ field.BLOCK.val)
    (ho : out.length + n.val ≤ Usize.max) :
    field.combine_loop0_loop1 ⟨0#usize, n⟩ out sums ⦃ r => r.length = out.length + n.val ∧
      (∀ j < out.length, r.val[j]! = out.val[j]!) ∧ ∀ i < n.val, r.val[out.length + i]!.val = sums.val[i]!.val % 3329 ⦄ := by
  unfold field.BLOCK at hn
  simp at hn
  unfold field.combine_loop0_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U16) => r.length = out.length + k ∧
      (∀ j < out.length, r.val[j]! = out.val[j]!) ∧ ∀ i < k, r.val[out.length + i]!.val = sums.val[i]!.val % 3329)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' x hk e ⟨h0, h1, h2⟩
    unfold field.combine_loop0_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : a = sums.val[k.val]! := by rw [ha]; simp_lists
    step as ⟨b, hb⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by scalar_tac, fun j hj => ?_, fun i hi => ?_⟩
    · rw [hy, ← h1 j hj]; simp_lists
    · by_cases c : i = k.val
      · subst c; rw [hy, ← ea, ← hb]; simp_lists
      · rw [hy, ← h2 i (by omega)]; simp_lists
  · rintro it it' x e hx
    unfold field.combine_loop0_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

/-- The weighted sum on plain indexes, the form that callers use. -/
theorem combine_at (w : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (which : Slice Usize) (s n : Usize)
    (hk : which.length ≤ 387) (hw : which.length ≤ w.length) (hwr : Reduced w.val) (hsn : s.val + n.val ≤ Usize.max)
    (hrow : ∀ k < which.length, which.val[k]!.val < rows.length ∧
      s.val + n.val ≤ (rows.val[which.val[k]!.val]!).length ∧
      ∀ i < n.val, (rows.val[which.val[k]!.val]!).val[s.val + i]!.val < 3329) :
    field.combine w rows which s n ⦃ r => r.length = n.val ∧ ∀ i < n.val,
      r.val[i]!.val = (∑ k ∈ range which.length, term w rows which (s.val + i) k) % 3329 ⦄ := by
  unfold field.combine field.combine_loop0
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec U16 × Usize => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ x.1.length = x.2.val ∧ ∀ i < x.2.val,
      x.1.val[i]!.val = (∑ k ∈ range which.length, term w rows which (s.val + i) k) % 3329) _ _ _ ?_
    ⟨by simp, by simp [alloc.vec.Vec.with_capacity], by simp⟩
  rintro ⟨out, d⟩ ⟨h0, h1, h2⟩
  dsimp only at h0 h1 h2
  unfold field.combine_loop0.body
  dsimp only
  split
  · step as ⟨i, hi⟩
    have hm : (if i < field.BLOCK then n - d else ok field.BLOCK) ⦃ m => 0 < m.val ∧ m.val ≤ field.BLOCK.val ∧ d.val + m.val ≤ n.val ⦄ := by
      unfold field.BLOCK
      split
      · step*; scalar_tac
      · simp only [spec_ok]; scalar_tac
    apply spec_bind hm
    rintro m ⟨m0, m1, m2⟩
    apply spec_bind (combine_sums w rows which s d m m1 hk hw hwr (by omega) fun k hk' =>
      ⟨(hrow k hk').1, by have := (hrow k hk').2.1; omega, fun j hj => by
        rw [Nat.add_assoc]; exact (hrow k hk').2.2 _ (by omega)⟩)
    intro sums hs
    apply spec_bind (combine_push out sums m m1 (by scalar_tac))
    rintro o ⟨o0, o1, o2⟩
    step as ⟨d', hd'⟩
    have hdn : d.val < n.val := by scalar_tac
    refine ⟨by omega, by omega, fun j hj => ?_, by omega⟩
    by_cases c : j < d.val
    · rw [o1 j (by omega), h2 j c]
    · have := o2 (j - d.val) (by omega)
      rw [h1, hs _ (by omega), show d.val + (j - d.val) = j by omega, show s.val + d.val + (j - d.val) = s.val + j by omega] at this
      exact this
  · simp only [spec_ok]
    have : d.val = n.val := by scalar_tac
    exact ⟨by omega, fun i hi => h2 i (by omega)⟩

theorem hankel_shrink {R : Usize} (sums : Std.Array U32 R) :
    field.hankel_loop0_loop0 ⟨0#usize, R⟩ sums ⦃ r => ∀ i < R.val, r.val[i]!.val = sums.val[i]!.val % 3329 ⦄ := by
  unfold field.hankel_loop0_loop0
  refine spec_mono (fill_loop _ (fun i (v : U32) => v.val = sums.val[i]!.val % 3329) _ _ sums (by simp) le_rfl ?_ ?_)
    fun r h i hi => h.1 i (by simp) hi
  · intro i it it' x _ hi e _ h2
    unfold field.hankel_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step*
    have ea : i1 = sums.val[i.val]! := by rw [← h2 _ (.inr le_rfl), i1_post]; simp_lists
    exact ⟨i3, by rw [← ea]; scalar_tac, by rw [a_post]⟩
  · intro it it' x e
    unfold field.hankel_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step*

theorem hankel_out {R : Usize} (sums : Std.Array U32 R) (out : Std.Array U16 R) :
    field.hankel_loop1 ⟨0#usize, R⟩ sums out ⦃ r => ∀ i < R.val, r.val[i]!.val = sums.val[i]!.val % 3329 ⦄ := by
  unfold field.hankel_loop1
  refine spec_mono (fill_loop _ (fun i (v : U16) => v.val = sums.val[i]!.val % 3329) _ _ out (by simp) le_rfl ?_ ?_)
    fun r h i hi => h.1 i (by simp) hi
  · intro i it it' x _ hi e _ _
    unfold field.hankel_loop1.body
    simp only [e, bind_tc_ok]
    step*
    have ea : i1 = sums.val[i.val]! := by rw [i1_post]; simp_lists
    exact ⟨i2, by rw [← ea, i2_post], by rw [a_post]⟩
  · intro it it' x e
    unfold field.hankel_loop1.body
    simp only [e, bind_tc_ok]
    step*

/-- After k columns a sum holds its value modulo 3329, and at most k mod 256 products were added since it was reduced. -/
theorem hankel_sums (R : Usize) (g x : Slice U16) (h : R.val + x.length ≤ g.length + 1) (hg : Reduced g.val)
    (hx : Reduced x.val) :
    field.hankel_loop0 ⟨0#usize, x.len⟩ g x (Array.repeat R 0#u32) ⦃ r => ∀ i < R.val,
      r.val[i]!.val % 3329 = (∑ j ∈ range x.length, g.val[i + j]!.val * x.val[j]!.val) % 3329 ⦄ := by
  unfold field.hankel_loop0
  refine index_loop _ (fun k (y : Std.Array U32 R) => ∀ i < R.val, y.val[i]!.val ≤ 3328 + k % 256 * (3328 * 3328) ∧
      y.val[i]!.val % 3329 = (∑ j ∈ range k, g.val[i + j]!.val * x.val[j]!.val) % 3329) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro i hi
    rw [zeros_at _ _ rfl i hi]; exact ⟨Nat.zero_le _, rfl⟩
  · rintro k it it' y hk e hy
    unfold field.hankel_loop0.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < x.length := by simpa using hk
    step as ⟨s, back, h1, h2⟩
    step as ⟨a, ha⟩
    have ea : a = x.val[k.val]! := by rw [ha]; simp_lists
    step as ⟨b, hb⟩
    step as ⟨s1, hs1, hs2⟩
    have hsl : s.length = R.val := by scalar_tac
    have hle : s.length ≤ s1.length := by omega
    step as ⟨s2, hs3, hs4⟩
    have key : ∀ i < R.val, (back s2).val[i]!.val ≤ 3328 + (k.val % 256 + 1) * (3328 * 3328) ∧ (back s2).val[i]!.val % 3329 =
        (∑ j ∈ range (k.val + 1), g.val[i + j]!.val * x.val[j]!.val) % 3329 := by
      intro i hi
      have e1 : (back s2).val = s2.val := by rw [h2]; simp [Array.from_slice, show s2.val.length = R.val by scalar_tac]
      have e3 : s1.val[i]! = g.val[i + k.val]! := by rw [hs1, Nat.add_comm i]; simp_lists
      obtain ⟨y0, y1⟩ := hy i hi
      have := Reduced.at hg (i + k.val)
      have := Reduced.at hx k.val
      have b1 : a.val * g.val[i + k.val]!.val ≤ 3328 * 3328 := Nat.mul_le_mul (by rw [ea]; omega) (by omega)
      rw [e1, hs4 i (by omega), h1, e3, Nat.mod_eq_of_lt (by omega), sum_range_succ, ← ea, Nat.mul_comm _ a.val]
      exact ⟨by omega, by omega⟩
    step as ⟨m, hm⟩
    split
    · apply spec_bind (hankel_shrink (back s2))
      intro z hz
      refine (spec_ok _).2 ⟨_, rfl, fun i hi => ?_⟩
      rw [hz i hi, Nat.mod_mod]
      exact ⟨by omega, (key i hi).2⟩
    · refine (spec_ok _).2 ⟨_, rfl, fun i hi => ⟨?_, (key i hi).2⟩⟩
      have : (k.val + 1) % 256 = k.val % 256 + 1 := by scalar_tac
      rw [this]; exact (key i hi).1
  · rintro it it' y e hy
    unfold field.hankel_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun i hi => (hy i hi).2⟩

/-- The Hankel product on plain indexes. -/
theorem hankel_at (R : Usize) (g x : Slice U16) (h : R.val + x.length ≤ g.length + 1) (hg : Reduced g.val)
    (hx : Reduced x.val) : field.hankel R g x ⦃ r => ∀ i < R.val,
      r.val[i]!.val = (∑ j ∈ range x.length, g.val[i + j]!.val * x.val[j]!.val) % 3329 ⦄ := by
  unfold field.hankel
  apply spec_bind (hankel_sums R g x h hg hx)
  intro sums hs
  exact spec_mono (hankel_out sums _) fun r hr i hi => by rw [hr i hi, hs i hi]

/-- The two products of one weight, over the places other than i. -/
theorem weights_products (xs : Slice U16) (x : U16) (i : Usize) (hx : Reduced xs.val) (hi : i.val < xs.length) :
    field.weights_loop0_loop0 ⟨0#usize, xs.len⟩ xs x i 1#u16 1#u16 ⦃ r =>
      fv r.1 = ∏ l ∈ range xs.length with l ≠ i.val, (fv x - fv xs.val[l]!) ∧
      fv r.2 = ∏ l ∈ range xs.length with l ≠ i.val, (fv xs.val[i.val]! - fv xs.val[l]!) ⦄ := by
  unfold field.weights_loop0_loop0
  refine index_loop _ (fun k (y : U16 × U16) => fv y.1 = ∏ l ∈ range k with l ≠ i.val, (fv x - fv xs.val[l]!) ∧
      fv y.2 = ∏ l ∈ range k with l ≠ i.val, (fv xs.val[i.val]! - fv xs.val[l]!)) _ _ _ _ (by simp)
    (by simp [fv]) ?_ ?_
  · rintro l it it' ⟨a, b⟩ hl e ⟨h1, h2⟩
    dsimp only at h1 h2
    unfold field.weights_loop0_loop0.body
    simp only [e, bind_tc_ok]
    have hl' : l.val < xs.length := by simpa using hl
    simp only [uncurry_apply_pair]
    split
    · have c : l.val ≠ i.val := by scalar_tac
      step as ⟨u, hu⟩
      have eu : u = xs.val[l.val]! := by rw [hu]; simp_lists
      have ru := eu ▸ Reduced.at hx l.val
      step as ⟨d1, _, hd1⟩
      step as ⟨a', _, ha'⟩
      step as ⟨v, hv⟩
      have ev : v = xs.val[i.val]! := by rw [hv]; simp_lists
      step as ⟨u', hu'⟩
      have eu' : u' = u := by rw [hu, hu']
      subst eu'
      step as ⟨d2, _, hd2⟩
      step as ⟨b', _, hb'⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [ha', hd1, h1, eu, prod_filter, prod_filter, prod_range_succ, if_pos c]
      · rw [hb', hd2, h2, eu, ev, prod_filter, prod_filter, prod_range_succ, if_pos c]
    · have c : ¬ l.val ≠ i.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [h1, prod_filter, prod_filter, prod_range_succ, if_neg c, mul_one]
      · rw [h2, prod_filter, prod_filter, prod_range_succ, if_neg c, mul_one]
  · rintro it it' ⟨a, b⟩ e hy
    unfold field.weights_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩

/-- Lagrange's weights on plain indexes. -/
theorem weights_at (xs : Slice U16) (x : U16) (hx : Reduced xs.val) :
    field.weights xs x ⦃ r => r.length = xs.length ∧ ∀ i < xs.length, r.val[i]!.val < 3329 ∧
      fv r.val[i]! = (∏ l ∈ range xs.length with l ≠ i, (fv x - fv xs.val[l]!)) *
        (∏ l ∈ range xs.length with l ≠ i, (fv xs.val[i]! - fv xs.val[l]!))⁻¹ ⦄ := by
  unfold field.weights field.weights_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U16) => r.length = k ∧ ∀ i < k, r.val[i]!.val < 3329 ∧
      fv r.val[i]! = (∏ l ∈ range xs.length with l ≠ i, (fv x - fv xs.val[l]!)) *
        (∏ l ∈ range xs.length with l ≠ i, (fv xs.val[i]! - fv xs.val[l]!))⁻¹) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro k it it' y hk e ⟨h0, h1⟩
    unfold field.weights_loop0.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < xs.length := by simpa using hk
    apply spec_bind (weights_products xs x k hx hk')
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    dsimp only at ha hb ⊢
    step as ⟨c, _, hc⟩
    step as ⟨d, d0, hd⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, by scalar_tac, fun i hi => ?_⟩
    by_cases q : i = k.val
    · have : z.val[i]! = d := by rw [hz, q]; simp_lists
      rw [this, hd, hc, ha, hb, q]; exact ⟨d0, rfl⟩
    · have : z.val[i]! = y.val[i]! := by rw [hz]; simp_lists
      rw [this]; exact h1 i (by omega)
  · rintro it it' y e hy
    unfold field.weights_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩

/-! ## The forms of the statement -/

theorem prod_fin (n i : ℕ) (hi : i < n) (f : ℕ → F) :
    ∏ l : Fin n with l ≠ ⟨i, hi⟩, f l = ∏ l ∈ range n with l ≠ i, f l := by
  rw [prod_filter, prod_filter, ← Fin.prod_univ_eq_prod_range (fun l => if l ≠ i then f l else 1)]
  exact prod_congr rfl fun l _ => by simp [Fin.ext_iff]

theorem fvs_at (l : List U16) (j : Fin (fvs l).length) : (fvs l)[j] = fv l[j.val]! := by
  have : j.val < l.length := by simpa [fvs] using j.isLt
  rw [getElem!_pos l j.val this]; exact List.getElem_map _

@[step] theorem combine_spec (w : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (which : Slice Usize) (s n : Usize)
    (hk : which.length ≤ 387) (hw : which.length ≤ w.length) (hwr : Reduced w.val) (hsn : s.val + n.val ≤ Usize.max)
    (hrow : ∀ k : Fin which.length, which.val[k].val < rows.length ∧
      s.val + n.val ≤ (rows.val[which.val[k].val]!).length ∧
      ∀ i < n.val, (rows.val[which.val[k].val]!).val[s.val + i]!.val < 3329) :
    field.combine w rows which s n ⦃ r => r.length = n.val ∧ Reduced r.val ∧ ∀ i : Fin r.length,
      fv r.val[i] = ∑ k : Fin which.length, fv w.val[k]! * fv (rows.val[which.val[k].val]!).val[s.val + i]! ⦄ := by
  have at_k (k : Fin which.length) : which.val[k] = which.val[k.val]! := (getElem!_pos which.val k.val k.isLt).symm
  refine spec_mono (combine_at w rows which s n hk hw hwr hsn fun k hk' => ?_) fun r ⟨r0, r1⟩ => ⟨r0, ?_, fun i => ?_⟩
  · simpa only [at_k] using hrow ⟨k, hk'⟩
  · exact reduced_of _ fun j hj => by rw [r1 j (r0 ▸ hj)]; exact Nat.mod_lt _ (by norm_num)
  · have : r.val[i] = r.val[i.val]! := (getElem!_pos r.val i.val i.isLt).symm
    rw [this, fv, r1 i (r0 ▸ i.isLt), ZMod.natCast_mod, Nat.cast_sum,
      ← Fin.sum_univ_eq_sum_range fun k => ((term w rows which (s.val + i) k : ℕ) : F)]
    exact sum_congr rfl fun k _ => by rw [at_k, term, Nat.cast_mul]; rfl

@[step] theorem hankel_spec (R : Usize) (g x : Slice U16) (h : R.val + x.length ≤ g.length + 1) (hg : Reduced g.val)
    (hx : Reduced x.val) : field.hankel R g x ⦃ r => Reduced r.val ∧
      ∀ i : Fin R.val, fv r.val[i]! = _root_.Seed.hankel R.val (vecOf g.val) (vecOf x.val) i ⦄ := by
  refine spec_mono (hankel_at R g x h hg hx) fun r hr => ⟨?_, fun i => ?_⟩
  · exact reduced_of _ fun j hj => by rw [hr j (by simpa using hj)]; exact Nat.mod_lt _ (by norm_num)
  · show ((r.val[i.val]!.val : ℕ) : F) = ∑ j : Fin x.val.length, _
    rw [hr i i.isLt, ZMod.natCast_mod, Nat.cast_sum,
      ← Fin.sum_univ_eq_sum_range fun j => ((g.val[i.val + j]!.val * x.val[j]!.val : ℕ) : F)]
    refine sum_congr rfl fun j _ => ?_
    have hj : i.val + j.val < g.val.length := by have := i.isLt; have := j.isLt; scalar_tac
    rw [dif_pos hj, Nat.cast_mul, getElem!_pos g.val _ hj, getElem!_pos x.val j.val j.isLt]; rfl

@[step] theorem weights_spec (xs : Slice U16) (x : U16) (hx : Reduced xs.val) :
    field.weights xs x ⦃ r => Reduced r.val ∧ fvs r.val = lagrange (fvs xs.val) (fv x) ⦄ := by
  have hn : (fvs xs.val).length = xs.length := by simp [fvs]
  refine spec_mono (weights_at xs x hx) fun r ⟨r0, r1⟩ => ⟨reduced_of _ fun j hj => (r1 j (r0 ▸ hj)).1,
    fvs_eq _ _ (by simpa [lagrange, fvs] using r0) fun j hj => ?_⟩
  have hj' : j < (fvs xs.val).length := by rw [hn, ← r0]; exact hj
  rw [(r1 j (hn ▸ hj')).2, lagrange, getElem!_pos (List.ofFn _) j (by rw [List.length_ofFn]; exact hj'), List.getElem_ofFn]
  simp only [fvs_at]
  rw [prod_fin _ j hj' fun l => fv x - fv xs.val[l]!, prod_fin _ j hj' fun l => fv xs.val[j]! - fv xs.val[l]!, hn]

/-- On distinct points, Lagrange's weights give the model's interpolation. -/
theorem lagrange_through {M : Type} [AddCommGroup M] [Module F M] (xs : List F) (hn : xs.Nodup) (y : F → M) (x : F) :
    ∑ k : Fin xs.length, (lagrange xs x)[k.val]! • y xs[k] = _root_.Seed.through xs.toFinset y x := by
  have inj : Function.Injective fun k : Fin xs.length => xs[k] := List.nodup_iff_injective_getElem.1 hn
  have img : xs.toFinset = univ.map ⟨_, inj⟩ := by
    ext a; simp [List.mem_iff_getElem, Fin.exists_iff]
  rw [_root_.Seed.through, img, sum_map]
  refine sum_congr rfl fun k _ => ?_
  rw [lagrange, getElem!_pos (List.ofFn _) k.val (by rw [List.length_ofFn]; exact k.isLt), List.getElem_ofFn,
    ← prod_inv_distrib, ← prod_mul_distrib]
  congr 1
  refine prod_bij (fun l _ => xs[l]) (fun l hl => ?_) (fun a _ b _ h => inj h) (fun b hb => ?_) fun l _ => ?_
  · simp only [mem_filter, mem_univ, true_and] at hl
    simp only [mem_erase, mem_map, mem_univ, true_and]
    exact ⟨fun h => hl (inj h), l, rfl⟩
  · simp only [mem_erase, mem_map, mem_univ, true_and] at hb
    obtain ⟨h, l, rfl⟩ := hb
    exact ⟨l, by simpa using fun c : l = k => h (by rw [c]), rfl⟩
  · exact (div_eq_mul_inv _ _).symm

theorem vectors : Vectors := ⟨add_assign_spec, sub_assign_spec, combine_spec, hankel_spec, weights_spec⟩

end Refine.Seed.Proof
