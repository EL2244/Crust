import Refine.GlazeJoined.Proof.Turn.Columns
import Refine.GlazeJoined.Proof.Cap.Transform
/-! # The reflections of the columns, the last rounding and the stretch -/
noncomputable section
namespace Refine.GlazeJoined.Turn
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze Glaze.Rotation

section
variable {r : Rot} (h : ranges.rotation r) (s : alloc.vec.Vec Short3) (hs : s.val.length = 257 ∧ ∀ t < 257, Coarse s.val[t]! (coarse r)[t]!)
include h hs
theorem across_spec (t a b : Usize) (ht : t.val ≤ a.val ∧ t.val < 257) (hab : a.val ≤ b.val ∧ b.val ≤ 257) (cols : alloc.vec.Vec Col) (Z : ℕ → ℕ → ℤ)
    (hZ : ∀ j, a.val ≤ j → j < b.val → Z j = columnAt r j (t.val + 1)) (hc : Cols cols Z) :
    glaze_joined.rotation.columns_loop1_loop0_loop0 ⟨a, b⟩ cols s t ⦃ c => Cols c fun j => if a.val ≤ j ∧ j < b.val then columnAt r j t.val else Z j ⦄ := by
  obtain ⟨l1, -⟩ := coarse_le r h t.val ht.2
  unfold glaze_joined.rotation.columns_loop1_loop0_loop0
  refine index_loop _ (fun k c => a.val ≤ k ∧ Cols c fun j => if a.val ≤ j ∧ j < k then columnAt r j t.val else Z j) _ _ _ _
    hab.1 ⟨le_rfl, hc.1, fun j hj i hi => (hc.2 j hj i hi).trans (congrFun (if_neg (by omega)).symm i)⟩ ?_ ?_
  · rintro j it it' c hj e ⟨tj, h1, h2⟩
    have old : ∀ i < 257, ent (c.val[j.val]!).val i = columnAt r j.val (t.val + 1) i := fun i hi =>
      (h2 _ (by omega) i hi).trans (congrFun ((if_neg (by omega)).trans (hZ _ tj hj)) i)
    obtain ⟨x, ex, hx⟩ := spec_imp_exists (vec_get s t (by omega))
    have cx := hx ▸ hs.2 _ ht.2
    obtain ⟨x1, x2, x3⟩ := x
    simp only [glaze_joined.rotation.columns_loop1_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, ex, uncurry_apply_pair]
    step as ⟨y, back, ey, eb⟩
    rw [← getElem!_pos c.val j.val (by omega)] at ey
    rw [← ey] at old
    have ly : y.val.length = 257 := by simp
    step as ⟨u, back1, u1, u2, u3⟩
    step with reflect_spec (x1, x2, x3) _ cx t.val (by omega) _ (columnAt_le r h j.val (t.val + 1) (by omega)) u (by rw [u1, l1, List.length_drop, ly])
      (fun i hi => by rw [← old _ (by omega), u1]; simp [ent]) as ⟨v, v1, v2⟩
    refine ⟨_, rfl, by omega, by rw [eb]; simpa using h1, fun k hk i hi => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst k
      beta_reduce
      rw [if_pos (by omega), columnAt_step, if_pos (by omega), u3, Tree.setSlice_end _ _ _ (by omega) (by omega), ent, List.getElem!_eq_getElem?_getD,
        List.getElem?_append, List.length_take_of_le (by omega)]
      split
      · rename_i c
        refine Eq.trans ?_ (if_neg (by omega)).symm
        rw [← old i hi, List.getElem?_take_of_lt c, ent, List.getElem!_eq_getElem?_getD]
      · have := v2 (i - t.val) (by omega)
        rwa [show t.val + (i - t.val) = i by omega, ent, List.getElem!_eq_getElem?_getD] at this
    · exact (h2 k hk i hi).trans (congrFun (if_congr (by omega) rfl rfl) i)
  · rintro it it' c e ⟨-, hc⟩
    simp only [glaze_joined.rotation.columns_loop1_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hc⟩
theorem group_spec (g n : Usize) (hg : 8 * g.val ≤ n.val ∧ n.val ≤ 257) (cols : alloc.vec.Vec Col) (Z : ℕ → ℕ → ℤ)
    (hZ : ∀ j, 8 * g.val ≤ j → j < n.val → Z j = columnAt r j 257) (hc : Cols cols Z) :
    glaze_joined.rotation.columns_loop1_loop0 ⟨0#usize, n⟩ cols s g n ⦃ c => Cols c fun j => if 8 * g.val ≤ j ∧ j < n.val then column r j else Z j ⦄ := by
  unfold glaze_joined.rotation.columns_loop1_loop0
  refine index_loop _ (fun k c => Cols c fun j => if 8 * g.val ≤ j ∧ j < n.val then columnAt r j (n.val - k) else Z j) _ _ _ _ (by simp)
    ⟨hc.1, fun j hj i hi => (hc.2 j hj i hi).trans ?_⟩ ?_ ?_
  · beta_reduce
    split
    · rename_i c
      rw [hZ j c.1 c.2, columnAt, columnAt, show j + 1 - 257 = 0 by omega, show j + 1 - (n.val - (0#usize).val) = 0 by simp; omega]; rfl
    · rfl
  · rintro k it it' c hk e hc
    simp only [glaze_joined.rotation.columns_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨t, ht⟩
    step as ⟨i1, h1⟩
    have mx : core.cmp.Ord.max.trait_default core.cmp.OrdUsize t i1 ⦃ x => x.val = max t.val i1.val ⦄ := by step*
    step with mx as ⟨a, ha⟩
    refine spec_bind (across_spec h s hs t a n (by omega) (by omega) c _ (fun j j1 j2 => ?_) hc) fun c' hc' =>
      (spec_ok _).2 ⟨c', rfl, hc'.1, fun j hj x hx => (hc'.2 j hj x hx).trans (congrFun ?_ x)⟩
    · rw [if_pos (by omega), show n.val - k.val = t.val + 1 by omega]
    · rw [show n.val - (k.val + 1) = t.val by omega, show n.val - k.val = t.val + 1 by omega]
      split_ifs <;> first | omega | rfl | (rw [columnAt_step r j t.val, if_neg (by omega)])
  · rintro it it' c e hc
    simp only [glaze_joined.rotation.columns_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [Nat.sub_self, ← column_eq] using hc⟩
end
theorem columns_spec {r : Rot} (h : ranges.rotation r) (g : ∀ t < 257, Lifted (r.vectors[t]!, r.signs[t]!)) (vs : Slice (alloc.vec.Vec I64))
    (hv : vs.val.map (ints ·.val) = r.vectors) : glaze_joined.rotation.columns vs ⦃ c => Cols c (column r) ⦄ := by
  have dim := dim_val
  unfold glaze_joined.rotation.columns
  have cl (a : Col) : (core.clone.CloneArray 257#usize core.clone.CloneI64).clone a = ok a := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 a fun x _ => rfl)
    exact e
  have rep {T : Type} [Inhabited T] (n i : ℕ) (x : T) (hi : i < n) : (List.replicate n x)[i]! = x := by simp [hi]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (cl _)) fun cols ⟨ec, lc⟩ => ?_
  have c0 : Cols cols fun _ _ => 0 := ⟨lc.trans dim, fun j hj i hi => by
    rw [ec, rep _ _ _ (dim ▸ hj), ent, Array.repeat_val, rep (257#usize).val _ _ hi]; rfl⟩
  step with start_spec h g vs hv cols c0 (alloc.vec.Vec.with_capacity Short3 glaze.rotation.DIM) rfl as ⟨c, s, h1, h2, h3⟩
  step as ⟨n, hn⟩
  unfold glaze_joined.rotation.columns_loop1
  refine index_loop _ (fun k c => Cols c fun j => if j < 8 * k then column r j else columnAt r j 257) _ _ _ _ (by simp) (by simpa using h1) ?_ ?_
  · rintro k it it' c hk e hc
    simp only [glaze_joined.rotation.columns_loop1.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    have mn : core.cmp.Ord.min.trait_default core.cmp.OrdUsize glaze.rotation.DIM i1 ⦃ x => x.val = min glaze.rotation.DIM.val i1.val ⦄ := by step*
    step with mn as ⟨a, ha⟩
    refine spec_bind (group_spec h s ⟨h2, h3⟩ k a (by omega) c _ (fun j j1 j2 => if_neg (by omega)) hc) fun c' hc' =>
      (spec_ok _).2 ⟨c', rfl, hc'.1, fun j hj x hx => (hc'.2 j hj x hx).trans (congrFun ?_ x)⟩
    beta_reduce
    split_ifs <;> first | omega | rfl
  · rintro it it' c e hc
    simp only [glaze_joined.rotation.columns_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hc.1, fun j hj i hi => (hc.2 j hj i hi).trans (congrFun (if_pos (by omega)) i)⟩

def entry13 (f : Flow) (r : Rot) (n : ℕ) : ℤ := (column r (n % 257) (n / 257) + (number (read f (4 * n) 4) % 2 ^ 27 : ℕ)) / 2 ^ 27
theorem dither_row (hw : Words64) {r : Rot} (h : ranges.rotation r) (cols : Slice Col) (hc : Cols ⟨cols⟩ (column r)) {f} (i : Usize) (hi : i.val < 257)
    (b : Std.Array U8 1028#usize) (hb : bytes b.val = read f (1028 * i.val) 1028) (out : alloc.vec.Vec I16)
    (h0 : out.val.length = 257 * 257 ∧ ∀ m < 257 * i.val, (out.val[m]!).val = entry13 f r m) :
    glaze_joined.rotation.dithered_loop0_loop0 ⟨0#usize, glaze.rotation.DIM⟩ cols glaze_joined.rotation.BITS out b i ⦃ o =>
      o.val.length = 257 * 257 ∧ ∀ m < 257 * (i.val + 1), (o.val[m]!).val = entry13 f r m ⦄ := by
  have dim := dim_val
  have inner : glaze_joined.rotation.INNER.val = 40 := by simp [glaze_joined.rotation.INNER]
  have rb : glaze_joined.rotation.BITS.val = 13 := by simp [glaze_joined.rotation.BITS]
  have mx := hw.max
  have at' (k : Usize) (hk : k.val < 1028) : Array.index_usize b k ⦃ x => byte x = f (1028 * i.val + k.val) ⦄ := by
    step as ⟨x, ex⟩
    have := List.getElem_of_eq hb (i := k.val) (by simpa using hk)
    simp only [bytes, Mldsa.read, List.getElem_map, List.getElem_ofFn] at this
    rw [ex]; exact this
  unfold glaze_joined.rotation.dithered_loop0_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec I16) => o.val.length = 257 * 257 ∧ ∀ m < 257 * i.val + k, (o.val[m]!).val = entry13 f r m)
    _ _ _ _ (by simp) h0 ?_ ?_
  · rintro j it it' out hj e ⟨h1, h2⟩
    rw [dim] at hj
    have cb := abs_le.1 (column_le r h i.val j.val hi hj)
    simp only [glaze_joined.rotation.dithered_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨k0, f0⟩
    step with at' k0 (by omega) as ⟨x0, g0⟩
    step as ⟨j1, _⟩
    step as ⟨k1, f1⟩
    step with at' k1 (by omega) as ⟨x1, g1⟩
    step as ⟨j2, _⟩
    step as ⟨k2, f2⟩
    step with at' k2 (by omega) as ⟨x2, g2⟩
    step as ⟨j3, _⟩
    step as ⟨k3, f3⟩
    step with at' k3 (by omega) as ⟨x3, g3⟩
    generalize e1 : core.num.U32.from_le_bytes (Array.make 4#usize [x0, x1, x2, x3]) = i1
    have e1' : i1.val = number (read f (4 * (257 * i.val + j.val)) 4) := by
      rw [← e1, u32_from_le, show bytes _ = [byte x0, byte x1, byte x2, byte x3] from rfl, g0, g1, g2, g3]
      simp only [Mldsa.read, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
      rw [show 1028 * i.val + k0.val = 4 * (257 * i.val + j.val) + 0 by omega, show 1028 * i.val + k1.val = 4 * (257 * i.val + j.val) + (0 + 1) by omega,
        show 1028 * i.val + k2.val = 4 * (257 * i.val + j.val) + (0 + 1 + 1) by omega, show 1028 * i.val + k3.val = 4 * (257 * i.val + j.val) + (0 + 1 + 1 + 1) by omega]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e3' : i3.val = 2 ^ 27 := by rw [e3, e2, inner, rb]; simp [U32.size, U32.numBits]
    step as ⟨i4, e4⟩
    have e5' : (i1 &&& i4).val = i1.val % 2 ^ 27 := and_low (by omega)
    have eu' := to64 (i1 &&& i4) (by omega)
    step with slice_read cols j (by rw [show cols.val.length = 257 from hc.1]; exact hj) as ⟨a, ea⟩
    step with arr_read a i (by simpa using hi) as ⟨i6, e6⟩
    have e6' : i6.val = column r j.val i.val := by rw [e6, ea]; exact hc.2 _ hj _ hi
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    have e9' : i9.val = entry13 f r (257 * i.val + j.val) := by
      rw [e9, shr_eq, e7, e6', eu', e5', e1', e8, inner, rb, entry13, show (257 * i.val + j.val) % 257 = j.val by omega,
        show (257 * i.val + j.val) / 257 = i.val by omega]
    have b9 : |i9.val| < 2 ^ 15 := by rw [e9, shr_eq, e7, e6', eu', e5', e8, inner, rb, abs_lt]; omega
    have p : i.val * glaze.rotation.DIM.val = 257 * i.val := by rw [dim, Nat.mul_comm]
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨_, back1, _, eb⟩
    refine ⟨_, rfl, by rw [eb]; simpa using h1, fun m hm => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rename_i c
      rw [c, e11, e10, p, ← e9', IScalar.cast_val_eq]
      exact bmod_small (k := 15) b9
    · exact h2 m (by omega)
  · rintro it it' o e h1
    simp only [glaze_joined.rotation.dithered_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [dim] at h1; exact h1⟩
theorem ints_eq_map {l : List I16} {n : ℕ} {g : ℕ → ℤ} (hl : l.length = n) (h : ∀ m < n, (l[m]!).val = g m) :
    ints l = (List.range n).map g := by
  refine List.ext_getElem (by rw [ints_length, List.length_map, List.length_range]; exact hl) fun m h5 h6 => ?_
  rw [List.length_map, List.length_range] at h6
  rw [← getElem!_pos, ints_get _ _ (by rw [← ints_length]; exact h5), h m h6, List.getElem_map, List.getElem_range]
theorem dithered_spec (hw : Words64) {r : Rot} (h : ranges.rotation r) (cols : Slice Col) (hc : Cols ⟨cols⟩ (column r)) {f} (d) (g : Gives d f 0) :
    glaze_joined.rotation.dithered cols glaze_joined.rotation.BITS d ⦃ o _ => ints o.val = (List.range (257 * 257)).map (entry13 f r) ⦄ := by
  have dim := dim_val
  have mx := hw.max
  unfold glaze_joined.rotation.dithered
  step as ⟨n, en⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun out ⟨_, lo⟩ => ?_
  unfold glaze_joined.rotation.dithered_loop0
  refine index_loop _ (fun k (s : glaze.draw.Draw × alloc.vec.Vec I16 × Std.Array U8 1028#usize) => Gives s.1 f (1028 * k) ∧
    s.2.1.val.length = 257 * 257 ∧ ∀ m < 257 * k, (s.2.1.val[m]!).val = entry13 f r m) _ _ _ _ (by simp) ⟨g, by rw [← dim, ← en]; exact lo, nofun⟩ ?_ ?_
  · rintro i it it' ⟨d, out, b⟩ hi e ⟨g, h3⟩
    simp only [glaze_joined.rotation.dithered_loop0.body, e, bind_tc_ok]
    step as ⟨s, back, hs, hb⟩
    have l4 : s.val.length = 1028 := by rw [hs]; simp
    step with fill_spec d s g as ⟨d1, s1, f1, f2, f3⟩
    rw [show s.length = 1028 from l4] at f1 f2 f3
    step with dither_row hw h cols hc i (dim ▸ hi) (back s1) (by rw [hb, back_val _ _ f1, f2]) out h3 as ⟨o, o1, o2⟩
    exact ⟨_, rfl, f3, o1, o2⟩
  · rintro it it' ⟨d, out, b4⟩ e ⟨-, h3, h4⟩
    simp only [glaze_joined.rotation.dithered_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ints_eq_map h3 fun m h6 => h4 m (by rw [dim]; exact h6)⟩

end Refine.GlazeJoined.Turn
