import Refine.Glaze.Proof.Rotation.Loops
import Refine.Glaze.Proof.Rotation.Mirror
/-! # Rotation::rounded computes the matrix -/
noncomputable section
namespace Refine.Glaze.Rotation
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze Classical Finset
open Common (Bytes)
open Mldsa (Gives read)

abbrev Col := Std.Array I64 257#usize
/-- Entry i of a list of words. -/
abbrev ent (l : List I64) (i : ℕ) : ℤ := (l[i]!).val
theorem dim_val : rotation.DIM.val = 257 := by simp [rotation.DIM]
theorem b_val : rotation.Rotation.rounded.B.val = 40 := by simp [rotation.Rotation.rounded.B]
theorem get_set {T : Type} [Inhabited T] (l : List T) (i j : ℕ) (x : T) (h : i < l.length) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · subst j; simp [h]
  · rename_i c; simp [List.getElem?_set_ne (Ne.symm c)]
theorem slice_read {T : Type} [Inhabited T] (s : Slice T) (i : Usize) (h : i.val < s.val.length) :
    s.index_usize i ⦃ x => x = s.val[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [ex, getElem!_pos]
theorem arr_read {T : Type} [Inhabited T] {N : Usize} (w : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    w.index_usize i ⦃ x => x = w.val[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [ex, getElem!_pos]
theorem vec_get {T : Type} [Inhabited T] (v : Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [ex, getElem!_pos]
theorem ints_get {ty} (l : List (IScalar ty)) (i : ℕ) (h : i < l.length) : (ints l)[i]! = (l[i]!).val := by
  rw [getElem!_pos l i h, getElem!_pos _ i (by simpa [ints] using h)]; simp [ints]
theorem entry_abs {z : ℕ → ℤ} (h : sq257 z ≤ 2 ^ 81) {i : ℕ} (hi : i < 257) : |z i| ≤ 2 ^ 41 := by
  refine abs_of_sq (by norm_num) ((single_le_sum (f := fun i => z i ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hi)).trans ?_)
  exact h.trans (by norm_num)

theorem dot_spec (w : List ℤ) (t : ℕ) (z : ℕ → ℤ) (len : Usize) (v : Col) (col : Slice I64) (hl : t + w.length = 257)
    (hn : len.val = w.length) (hc : col.val.length = w.length) (hv : ∀ i < w.length, ent v.val i = w[i]!)
    (hz : ∀ i < w.length, ent col.val i = z (t + i)) (hw : sq w ≤ 2 ^ 69) (hq : sq257 z ≤ 2 ^ 81) :
    rotation.Rotation.rounded_loop1_loop1_loop0 ⟨0#usize, len⟩ v col 0#i128 ⦃ d =>
      d.val = ∑ i ∈ range w.length, w[i]! * z (t + i) ⦄ := by
  have bd (n : ℕ) (h : n ≤ w.length) : |∑ i ∈ range n, w[i]! * z (t + i)| ≤ 2 ^ 75 :=
    abs_of_sq (by norm_num) ((dot_le w t n z hl h).trans ((mul_le_mul hw hq (sq257_nonneg z) (by norm_num)).trans (by norm_num)))
  unfold rotation.Rotation.rounded_loop1_loop1_loop0
  refine index_loop _ (fun k d => d.val = ∑ i ∈ range k, w[i]! * z (t + i)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' d hi e h
    rw [hn] at hi
    have b0 := abs_le.1 (bd i.val hi.le)
    have b1 := abs_le.1 (bd (i.val + 1) hi)
    rw [sum_range_succ] at b1 ⊢
    simp only [rotation.Rotation.rounded_loop1_loop1_loop0.body, e, bind_tc_ok]
    step with arr_read v i (by simp; omega) as ⟨a, ea⟩
    step as ⟨a1, ea1⟩
    step with slice_read col i (by omega) as ⟨b, eb⟩
    step as ⟨b1', eb1⟩
    have p : a1.val * b1'.val = w[i.val]! * z (t + i.val) := by
      rw [← hv _ hi, ← hz _ hi, ea1, eb1, ea, eb]; simp [ent]
    step as ⟨m, em⟩
    step as ⟨d1, ed⟩
    exact ⟨_, rfl, by rw [ed, em, p, h]⟩
  · intro it it' d e h
    simp only [rotation.Rotation.rounded_loop1_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩

theorem update_spec (w : List ℤ) (t : ℕ) (z : ℕ → ℤ) (len : Usize) (v : Col) (col : Slice I64) (a : I64) (hl : t + w.length = 257)
    (hn : len.val = w.length) (hc : col.val.length = w.length) (hv : ∀ i < w.length, ent v.val i = w[i]!)
    (hz : ∀ i < w.length, ent col.val i = z (t + i)) (hq : sq257 z ≤ 2 ^ 81) (ha : ∀ i : ℕ, |a.val * w[i]!| ≤ 2 ^ 62) :
    rotation.Rotation.rounded_loop1_loop1_loop1 ⟨0#usize, len⟩ v col a ⦃ c => c.val.length = w.length ∧
      ∀ i < w.length, ent c.val i = z (t + i) - roundedUp (a.val * w[i]!) 20 ⦄ := by
  unfold rotation.Rotation.rounded_loop1_loop1_loop1
  refine index_loop _ (fun k c => c.val.length = w.length ∧ ∀ i < w.length, ent c.val i =
    if i < k then z (t + i) - roundedUp (a.val * w[i]!) 20 else z (t + i)) _ _ _ _ (by simp) ⟨hc, by simpa using hz⟩ ?_ ?_
  · rintro i it it' c hi e ⟨h1, h2⟩
    rw [hn] at hi
    have b0 := abs_le.1 (ha i.val)
    have b1 := abs_le.1 (entry_abs hq (show t + i.val < 257 by omega))
    have b2 := abs_le.1 (roundedUp_abs (b := 2 ^ 42) (s := 20) (by norm_num) ((ha i.val).trans (by norm_num)))
    simp only [rotation.Rotation.rounded_loop1_loop1_loop1.body, e, bind_tc_ok]
    step with arr_read v i (by simp; omega) as ⟨x, ex⟩
    have p : a.val * x.val = a.val * w[i.val]! := by rw [← hv _ hi, ex]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e3' : i3.val = 2 ^ 19 := by rw [e3, shl64 (by norm_num)]; norm_num
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have e5' : i5.val = roundedUp (a.val * w[i.val]!) 20 := by rw [e5, shr_eq, e4, e3', e2, p]; rfl
    step with slice_read c i (by omega) as ⟨y, ey⟩
    have ey' : y.val = z (t + i.val) := by rw [ey]; exact (h2 _ hi).trans (if_neg (lt_irrefl _))
    step as ⟨i7, e7⟩
    step as ⟨s, es⟩
    refine ⟨_, rfl, by rw [es]; simpa using h1, fun j hj => ?_⟩
    rw [es, ent, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst j; rw [if_pos (Nat.lt_succ_self _), e7, ey', e5']
    · refine (h2 j hj).trans (if_congr (by omega) rfl rfl)
  · rintro it it' c e ⟨h1, h2⟩
    simp only [rotation.Rotation.rounded_loop1_loop1_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => (h2 i hi).trans (if_pos (hn ▸ hi))⟩

theorem back_col (a : Col) (t : ℕ) (l : List I64) (h) :
    (a.from_slice (Slice.from (a.to_slice.val.setSlice! t l) h)).val = a.val.setSlice! t l := by
  rw [Array.from_slice, dif_pos (by simp)]
  simp
/-- The columns hold the values Z. -/
def Cols (c : Vec Col) (Z : ℕ → ℕ → ℤ) : Prop := c.val.length = 257 ∧ ∀ j < 257, ∀ i < 257, ent (c.val[j]!).val i = Z j i
theorem columns_spec (w : List ℤ) (t len : Usize) (v : Col) (q : I128) (cols : Vec Col) (Z : ℕ → ℕ → ℤ)
    (hl : t.val + w.length = 257) (hn : len.val = w.length) (hv : ∀ i < w.length, ent v.val i = w[i]!) (hq : q.val = sq w)
    (h0 : q.val ≠ 0) (hw : sq w ≤ 2 ^ 69) (hZ : ∀ j < 257, sq257 (Z j) ≤ 2 ^ 81) (hc : Cols cols Z) :
    rotation.Rotation.rounded_loop1_loop1 ⟨t, rotation.DIM⟩ cols t len v q ⦃ c =>
      Cols c fun j => if t.val ≤ j then reflect 20 w t.val (Z j) else Z j ⦄ := by
  have dim := dim_val
  unfold rotation.Rotation.rounded_loop1_loop1
  refine index_loop _ (fun k c => t.val ≤ k ∧ Cols c fun j => if t.val ≤ j ∧ j < k then reflect 20 w t.val (Z j) else Z j) _ _ _ _
    (by omega) ⟨le_rfl, hc.1, fun j hj i hi => (hc.2 j hj i hi).trans (congrFun (if_neg (by omega)).symm i)⟩ ?_ ?_
  · rintro j it it' c hj e ⟨tj, h1, h2⟩
    rw [dim] at hj
    have zj := hZ _ hj
    have old : ∀ i < 257, ent (c.val[j.val]!).val i = Z j.val i := fun i hi =>
      (h2 _ hj i hi).trans (congrFun (if_neg (by omega)) i)
    simp only [rotation.Rotation.rounded_loop1_loop1.body, e, bind_tc_ok]
    step as ⟨a, back, ea, eb⟩
    rw [← getElem!_pos c.val j.val (by omega)] at ea
    rw [← ea] at old
    have la : a.val.length = 257 := by simp
    simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut]
    rw [if_pos (by simp; omega)]
    simp only [bind_tc_ok]
    generalize hcol : a.to_slice.drop t = col
    have cv : col.val = a.val.drop t.val := by rw [← hcol]; simp
    have cl : col.val.length = w.length := by rw [cv, List.length_drop]; omega
    have cz : ∀ i < w.length, ent col.val i = Z j.val (t.val + i) := fun i hi => by
      rw [← old _ (by omega), cv]; simp [ent]
    step with dot_spec w t.val (Z j.val) len v col hl hn cl hv cz hw zj as ⟨d, ed⟩
    have bd : |d.val| ≤ 2 ^ 75 := ed ▸ abs_of_sq (by norm_num) ((dot_le w t.val _ _ hl le_rfl).trans
      ((mul_le_mul hw zj (sq257_nonneg _) (by norm_num)).trans (by norm_num)))
    have := abs_le.1 bd
    obtain ⟨c1, c2⟩ := coefficient_le 20 w t.val (Z j.val) hl
    rw [← ed] at c1 c2
    have big : (4 : ℤ) * 4 ^ 20 * sq257 (Z j.val) ≤ (2 ^ 62) ^ 2 := (mul_le_mul_of_nonneg_left zj (by norm_num)).trans (by norm_num)
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    have e1' : i1.val = 2 * d.val * 2 ^ 20 := by rw [e1, ei]; exact shl128 (by rw [abs_lt]; simp; omega)
    have q0 := sq_nonneg' w
    step as ⟨al, eal⟩
    step as ⟨al1, eal1⟩
    have ea' : al1.val = (2 * d.val * 2 ^ 20).tdiv (sq w) := by
      rw [eal1, IScalar.cast_val_eq, eal, e1', hq]
      exact bmod_small (k := 63) ((abs_of_sq (by norm_num) (c1.trans big)).trans_lt (by norm_num))
    step with update_spec w t.val (Z j.val) len v col al1 hl hn cl hv cz zj
      (fun i => ea' ▸ abs_of_sq (by norm_num) ((c2 i).trans big)) as ⟨col1, l1, v1⟩
    refine ⟨_, rfl, by omega, by rw [eb]; simpa using h1, fun k hk i hi => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst k
      beta_reduce
      rw [if_pos ⟨tj, Nat.lt_succ_self _⟩, back_col]
      simp only [reflect, ← ed, ← ea']
      split
      · rename_i ti
        have := v1 (i - t.val) (by omega)
        rw [show t.val + (i - t.val) = i by omega] at this
        rw [← this, ent, List.getElem!_setSlice!_middle _ _ _ _ (by omega)]
      · rw [← old i hi, ent, List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
    · exact (h2 k hk i hi).trans (congrFun (if_congr (by omega) rfl rfl) i)
  · rintro it it' c e ⟨-, h1, h2⟩
    simp only [rotation.Rotation.rounded_loop1_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun j hj i hi => (h2 j hj i hi).trans (congrFun (if_congr (by omega) rfl rfl) i)⟩

theorem vector_get (r : rotation.Rotation) (t : ℕ) (ht : t < r.vectors.val.length) :
    (rotOf r).vectors[t]! = ints (r.vectors.val[t]!).val := by
  rw [getElem!_pos r.vectors.val t ht, getElem!_pos _ t (by simpa [rotOf] using ht)]; simp [rotOf]
theorem coarse_spec (r) (h : ranges.rotation (rotOf r)) (t len : Usize) (ht : t.val < 257) (hn : len.val = 257 - t.val) (v0 : Col) :
    rotation.Rotation.rounded_loop1_loop0 ⟨0#usize, len⟩ r t v0 0#i128 ⦃ r' v q => r' = r ∧
      (∀ i < len.val, ent v.val i = ((coarse (rotOf r))[t.val]!)[i]!) ∧ q.val = sq (coarse (rotOf r))[t.val]! ⦄ := by
  obtain ⟨l1, l2⟩ := coarse_le _ h t.val ht
  obtain ⟨u1, -, u2⟩ := h.2.2.2.2.2 t.val ht
  have lv : r.vectors.val.length = 257 := by simpa [rotOf] using h.1
  have dn : rotation.Rotation.rounded.DOWN.val = 3 := by simp [rotation.Rotation.rounded.DOWN]
  have get := coarse_get h ht
  generalize (coarse (rotOf r))[t.val]! = w at *
  have part (n : ℕ) (hn : n ≤ w.length) : 0 ≤ ∑ i ∈ range n, w[i]! ^ 2 ∧ ∑ i ∈ range n, w[i]! ^ 2 ≤ 2 ^ 69 :=
    ⟨sum_nonneg fun _ _ => sq_nonneg _, (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hn) fun _ _ _ => sq_nonneg _).trans
      ((sq_eq_sum w).symm.le.trans l2)⟩
  unfold rotation.Rotation.rounded_loop1_loop0
  refine index_loop _ (fun k s => (∀ i < k, ent s.1.val i = w[i]!) ∧ s.2.val = ∑ i ∈ range k, w[i]! ^ 2) _ _ _ _ (by simp)
    ⟨nofun, rfl⟩ ?_ ?_
  · rintro i it it' ⟨v, q⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    have b0 := part i.val (by omega)
    have b1 := part (i.val + 1) (by omega)
    rw [sum_range_succ] at b1 ⊢
    rw [vector_get r _ (by omega)] at u1 u2 get
    simp only [rotation.Rotation.rounded_loop1_loop0.body, e, bind_tc_ok]
    step with vec_get r.vectors t (by omega) as ⟨x, ex⟩
    rw [← ex] at u1 u2 get
    rw [ints_length] at u1
    step with vec_get x i (by omega) as ⟨y, ey⟩
    have yb : |y.val| ≤ 2 ^ 37 := abs_of_sq (by norm_num) (by
      rw [ey, ← ints_get _ _ (by omega)]; exact (entry_le _ _).trans (u2.le.trans (by norm_num)))
    have := abs_le.1 yb
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e3' : i3.val = 2 ^ 2 := by rw [e3, e2, dn, shl64 (by norm_num)]; norm_num
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have e5' : i5.val = w[i.val]! := by rw [get, map_get, ints_get _ _ (by omega), ← ey, e5, shr_eq, e4, e3', dn]; rfl
    step as ⟨v2, ev⟩
    have at' : v2.val[i.val]! = i5 := by rw [ev, Array.set_val_eq, get_set _ _ _ _ (by simp; omega), if_pos rfl]
    step with arr_read v2 i (by simp; omega) as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step with arr_read v2 i (by simp; omega) as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    have p : i7.val * i9.val = w[i.val]! ^ 2 := by rw [e7, e9, e6, e8, at', ← e5', pow_two]; simp
    step as ⟨i10, e10⟩
    step as ⟨q1, eq1⟩
    refine ⟨_, rfl, fun j hj => ?_, by rw [eq1, e10, p, h2]⟩
    rw [ent, ev, Array.set_val_eq, get_set _ _ _ _ (by simp; omega)]
    split
    · subst j; exact e5'
    · exact h1 j (by omega)
  · rintro it it' ⟨v, q⟩ e ⟨h1, h2⟩
    simp only [rotation.Rotation.rounded_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, by rw [sq_eq_sum, l1, ← hn]; exact h2⟩

theorem columnAt_step (r : Rot) (j t : ℕ) : columnAt r j t =
    if t ≤ j then reflect 20 (coarse r)[t]! t (columnAt r j (t + 1)) else columnAt r j (t + 1) := by
  unfold columnAt
  split
  · rw [show j + 1 - t = (j + 1 - (t + 1)) + 1 by omega, List.range'_succ, List.foldr_cons]
  · rw [show j + 1 - t = 0 by omega, show j + 1 - (t + 1) = 0 by omega]; rfl
theorem reflect_zero (w : List ℤ) (t : ℕ) (z : ℕ → ℤ) (h : sq w = 0) : reflect 20 w t z = z := by
  funext i
  simp [reflect, h, roundedUp]
theorem mirrors_spec (r) (h : ranges.rotation (rotOf r)) (cols : Vec Col) (hc : Cols cols fun j => columnAt (rotOf r) j 257) :
    rotation.Rotation.rounded_loop1 ⟨⟨0#usize, rotation.DIM⟩⟩ r cols ⦃ r' c => r' = r ∧ Cols c (column (rotOf r)) ⦄ := by
  have dim := dim_val
  unfold rotation.Rotation.rounded_loop1
  refine down_loop _ (fun t s => s.1 = r ∧ Cols s.2 fun j => columnAt (rotOf r) j t) _ _ _ ⟨rfl, by rw [dim]; exact hc⟩ ?_ ?_
  · rintro t it it' ⟨r0, c⟩ ht e ⟨h1, h2⟩
    dsimp only at h1 h2
    subst r0
    rw [dim] at ht
    obtain ⟨l1, l2⟩ := coarse_le _ h t.val ht
    simp only [rotation.Rotation.rounded_loop1.body, e, bind_tc_ok]
    step as ⟨len, el⟩
    step with coarse_spec _ h t len ht (by omega) as ⟨r', v, q, er, ev, eq⟩
    subst er
    split
    · rename_i z
      refine (spec_ok _).2 ⟨_, rfl, rfl, h2.1, fun j hj i hi => ?_⟩
      beta_reduce
      rw [columnAt_step, reflect_zero _ _ _ (by rw [← eq, z]; rfl), ite_self]
      exact h2.2 j hj i hi
    · rename_i z
      step with columns_spec _ t len v q c _ (by omega) (by omega) (fun i hi => ev i (by omega)) eq
        (fun e0 => z (IScalar.eq_of_val_eq e0)) l2 (fun j hj => columnAt_le _ h j (t.val + 1) hj) h2 as ⟨c1, h3⟩
      exact ⟨_, rfl, rfl, h3.1, fun j hj i hi => by beta_reduce; rw [columnAt_step]; exact h3.2 j hj i hi⟩
  · rintro it it' ⟨r0, c⟩ e ⟨h1, h2⟩
    dsimp only at h1 h2
    subst r0
    simp only [rotation.Rotation.rounded_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h2.1, fun j hj i hi => by rw [column_eq]; exact h2.2 j hj i hi⟩

theorem start_spec (r) (h : ranges.rotation (rotOf r)) (cols : Vec Col) (hc : Cols cols fun _ _ => 0) :
    rotation.Rotation.rounded_loop0 ⟨0#usize, rotation.DIM⟩ r cols ⦃ r' c => r' = r ∧ Cols c fun j => columnAt (rotOf r) j 257 ⦄ := by
  have dim := dim_val
  have b := b_val
  have ls : r.signs.val.length = 257 := by simpa [rotOf] using h.2.2.1
  unfold rotation.Rotation.rounded_loop0
  refine index_loop _ (fun k c => Cols c fun j i => if j < k ∧ i = j then -(rotOf r).signs[j]! * 2 ^ 40 else 0) _ _ _ _ (by simp)
    (by simpa using hc) ?_ ?_
  · rintro j it it' c hj e ⟨h1, h2⟩
    rw [dim] at hj
    have sg := sign_of h hj
    simp only [rotation.Rotation.rounded_loop0.body, e, bind_tc_ok]
    step with vec_get r.signs j (by omega) as ⟨s, es⟩
    have es' : s.val = (rotOf r).signs[j.val]! := by rw [es, ← ints_get _ _ (by omega)]; rfl
    rw [← es'] at sg
    step as ⟨i1, e1⟩
    have e1' : i1.val = s.val := by rw [e1]; simp
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e3' : i3.val = -s.val * 2 ^ 40 := by rw [e3, e2, e1', b]; exact shl64 (by rw [abs_lt]; omega)
    step as ⟨a, back, ea, eb⟩
    rw [← getElem!_pos c.val j.val (by omega)] at ea
    step as ⟨a1, ea1⟩
    refine ⟨_, rfl, by rw [eb]; simpa using h1, fun k hk i hi => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst k
      beta_reduce
      rw [ent, ea1, Array.set_val_eq, get_set _ _ _ _ (by simp; omega)]
      split
      · subst i; rw [if_pos ⟨Nat.lt_succ_self _, rfl⟩, e3', es']
      · rename_i c'
        rw [if_neg fun x => c' x.2, ea]
        exact (h2 _ hk i hi).trans (if_neg fun x => c' x.2)
    · exact (h2 k hk i hi).trans (if_congr (by omega) rfl rfl)
  · rintro it it' c e ⟨h1, h2⟩
    simp only [rotation.Rotation.rounded_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, h1, fun j hj i hi => (h2 j hj i hi).trans ?_⟩
    simp only [columnAt, show j + 1 - 257 = 0 by omega, List.range'_zero, List.foldr_nil]
    exact if_congr (by omega) rfl rfl

/-- Entry n of the matrix. -/
def entry (f : Flow) (r : Rot) (n : ℕ) : ℤ :=
  (column r (n % 257) (n / 257) + (number (read f (4 * n) 4) % 2 ^ 26 : ℕ)) / 2 ^ 26
/-- The first n entries are written, and the stream stands after them. -/
def Written (f : Flow) (r : Rot) (n : ℕ) (d : draw.Draw) (out : Vec I16) : Prop :=
  Gives d f (4 * n) ∧ out.val.length = 257 * 257 ∧ ∀ m < n, (out.val[m]!).val = entry f r m
theorem row_spec (hw : Words64) {r : Rot} (h : ranges.rotation r) (cols : Vec Col) (hc : Cols cols (column r)) {f} (i : Usize)
    (hi : i.val < 257) (d out b4) (h0 : Written f r (257 * i.val) d out) :
    rotation.Rotation.rounded_loop2_loop0 ⟨0#usize, rotation.DIM⟩ cols d out b4 i ⦃ d' out' _ =>
      Written f r (257 * (i.val + 1)) d' out' ⦄ := by
  have dim := dim_val
  have b := b_val
  have rb : rotation.ROTATION_BITS.val = 14 := by simp [rotation.ROTATION_BITS]
  have mx := hw.max
  unfold rotation.Rotation.rounded_loop2_loop0
  refine index_loop _ (fun k (s : draw.Draw × Vec I16 × Std.Array U8 4#usize) => Written f r (257 * i.val + k) s.1 s.2.1) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro j it it' ⟨d, out, b4⟩ hj e ⟨g, h1, h2⟩
    dsimp only at g h1 h2
    rw [dim] at hj
    have cb := abs_le.1 (column_le r h i.val j.val hi hj)
    simp only [rotation.Rotation.rounded_loop2_loop0.body, e, bind_tc_ok]
    step as ⟨s, back, hs, hb⟩
    have l4 : s.val.length = 4 := by rw [hs]; simp
    step with fill_spec d s g as ⟨d1, s1, f1, f2, f3⟩
    rw [show s.length = 4 from l4] at f1 f2 f3
    rw [show lift (core.num.U32.from_le_bytes (back s1)) = ok _ from rfl, bind_tc_ok]
    generalize e1 : core.num.U32.from_le_bytes (back s1) = i1
    have e1' : i1.val = number (read f (4 * (257 * i.val + j.val)) 4) := by rw [← e1, u32_from_le, hb, back_val _ _ f1, f2]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e3' : i3.val = 2 ^ 26 := by rw [e3, e2, b, rb]; simp [U32.size, U32.numBits]
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have e5' : i5.val = i1.val % 2 ^ 26 := by rw [e5]; exact and_low (by omega)
    step as ⟨u, eu⟩
    have eu' : u.val = (i1.val % 2 ^ 26 : ℕ) := by
      rw [eu, UScalar.hcast_val_eq, e5']; exact bmod_small (k := 63) (by rw [abs_lt]; omega)
    step with vec_get cols j (by rw [hc.1]; exact hj) as ⟨a, ea⟩
    step with arr_read a i (by simpa using hi) as ⟨i6, e6⟩
    have e6' : i6.val = column r j.val i.val := by rw [e6, ea]; exact hc.2 _ hj _ hi
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    have e9' : i9.val = entry f r (257 * i.val + j.val) := by
      rw [e9, shr_eq, e7, e6', eu', e1', e8, b, rb, entry, show (257 * i.val + j.val) % 257 = j.val by omega,
        show (257 * i.val + j.val) / 257 = i.val by omega]
    have b9 : |i9.val| < 2 ^ 15 := by rw [e9, shr_eq, e7, e6', eu', e8, b, rb, abs_lt]; omega
    have p : i.val * rotation.DIM.val = 257 * i.val := by rw [dim, Nat.mul_comm]
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨_, back1, _, eb⟩
    step as ⟨i12, e12⟩
    refine ⟨_, rfl, f3, by rw [eb]; simpa using h1, fun m hm => ?_⟩
    dsimp only
    rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rename_i c
      rw [c, e11, e10, p, ← e9', e12, IScalar.cast_val_eq]
      exact bmod_small (k := 15) b9
    · exact h2 m (by omega)
  · rintro it it' ⟨d, out, b4⟩ e h1
    simp only [rotation.Rotation.rounded_loop2_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [dim] at h1; exact h1⟩

theorem matrix_length' (H : Hash) (r : Rot) : (matrix H r).length = 257 * 257 := by
  rw [matrix, List.length_map, List.length_range]
theorem get_of_range {l : List ℤ} {k : ℕ} {f : ℕ → ℤ} (e : l = (List.range k).map f) (m : ℕ) (h : m < l.length) : l[m] = f m := by
  subst e; rw [List.getElem_map, List.getElem_range]
theorem matrix_eq (H : Hash) (r : Rot) :
    matrix H r = (List.range (257 * 257)).map (entry (stream H "glaze/rotation-round" [r.tag]) r) := rfl
theorem rounded_matrix (hw : Words64) (r) (h : ranges.rotation (rotOf r)) :
    rotation.Rotation.rounded r ⦃ v => ints v.val = matrix cshake (rotOf r) ⦄ := by
  have dim := dim_val
  have mx := hw.max
  have tag : r.name.val.length < 2 ^ 10 := by simpa [rotOf] using h.2.2.2.2.1
  unfold rotation.Rotation.rounded
  have cl (a : Col) : (core.clone.CloneArray 257#usize core.clone.CloneI64).clone a = ok a := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 a fun x _ => rfl)
    exact e
  have rep {T : Type} [Inhabited T] (n i : ℕ) (x : T) (hi : i < n) : (List.replicate n x)[i]! = x := by simp [hi]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (cl _)) fun cols ⟨ec, lc⟩ => ?_
  have c0 : Cols cols fun _ _ => 0 := ⟨lc.trans dim, fun j hj i hi => by
    rw [ec, rep _ _ _ (dim ▸ hj), ent, Array.repeat_val, rep (257#usize).val _ _ hi]; rfl⟩
  step with start_spec r h cols c0 as ⟨r1, c1, er, h1⟩
  subst er
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  step with mirrors_spec _ h c1 h1 as ⟨r2, c2, er, h2⟩
  subst er
  step as ⟨s1, es⟩
  have nm : Named (Rust.toStr "glaze/rotation-round") "glaze/rotation-round" :=
    ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  step with draw_new_spec nm s1 (by rw [es]; simp; omega) as ⟨d, g⟩
  rw [show parts s1.val = [(rotOf r2).tag] by rw [es]; simp [parts, rotOf]] at g
  step as ⟨n, en⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun out ⟨_, lo⟩ => ?_
  unfold rotation.Rotation.rounded_loop2
  refine index_loop _ (fun k (s : draw.Draw × Vec I16 × Std.Array U8 4#usize) => Written _ (rotOf r2) (257 * k) s.1 s.2.1) _ _ _ _ (by simp)
    ⟨g, by rw [← dim, ← en]; exact lo, nofun⟩ ?_ ?_
  · rintro i it it' ⟨d, out, b4⟩ hi e h3
    simp only [rotation.Rotation.rounded_loop2.body, e, bind_tc_ok]
    step with row_spec hw h c2 h2 i (dim ▸ hi) d out b4 h3 as ⟨d1, out1, b41, h4⟩
    exact ⟨_, rfl, h4⟩
  · rintro it it' ⟨d, out, b4⟩ e ⟨-, h3, h4⟩
    simp only [rotation.Rotation.rounded_loop2.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by rw [ints_length, matrix_length']; exact h3) fun m h5 h6 => ?_⟩
    rw [matrix_length'] at h6
    rw [← getElem!_pos, ints_get _ _ (by rw [← ints_length]; exact h5), h4 m (by rw [dim]; exact h6),
      get_of_range (matrix_eq ..)]

end Refine.Glaze.Rotation
