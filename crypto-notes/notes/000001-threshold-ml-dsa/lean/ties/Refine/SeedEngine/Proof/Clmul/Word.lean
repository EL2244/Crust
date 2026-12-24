import Refine.SeedEngine.Proof.Clmul.Math
import Rust.Clmul.Funs
/-! # The product of two words -/
noncomputable section
namespace Refine.SeedEngine.Proof.Gaps
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset

theorem get_set {T : Type} [Inhabited T] (l : List T) {i : ℕ} (h : i < l.length) (v : T) (j : ℕ) :
    (l.set i v)[j]! = if j = i then v else l[j]! := by
  split
  · subst_vars; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem get_array {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) (v : T) (j : ℕ) :
    (a.set i v).val[j]! = if j = i.val then v else a.val[j]! := by
  rw [Array.set_val_eq, get_set _ (by simpa using h)]
/-- Reads of arrays and slices, in the form with a default. -/
theorem read_array {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) :
    a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem read_slice {T : Type} [Inhabited T] (a : Slice T) (i : Usize) (h : i.val < a.val.length) :
    a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem cast128_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  have hx : x.val < 2 ^ 64 := x.hBounds
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (show x.val < 2 ^ 128 by omega)
theorem cast64_val (x : U128) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by rw [UScalar.cast_val_eq]; rfl
theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem mul128 (x y : U128) (hx : x.val < 2 ^ 64) (hy : y.val < 2 ^ 64) : (core.num.U128.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.U128.wrapping_mul_val_eq, Scalar.size_eq]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_eq (Nat.mul_lt_mul'' hx hy) (by norm_num))
theorem shifted (i : Usize) (h : i.val < 4) : clmul.soft.M <<< i ⦃ r => r.val = mask i.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, size64, clmul.soft.M]; rfl

theorem parts_spec (a b : U64) (x : Array U128 4#usize) (y : Array U128 8#usize) :
    clmul.soft.word_loop0 ⟨0#usize, 4#usize⟩ a b x y ⦃ r =>
      (∀ j < 4, r.1.val[j]!.val = partX a.val j) ∧ ∀ j < 8, r.2.val[j]!.val = partY b.val (j % 4) ⦄ := by
  unfold clmul.soft.word_loop0
  refine index_loop _ (fun k s => (∀ j < k, s.1.val[j]!.val = partX a.val j) ∧
    ∀ j < 8, j % 4 < k → s.2.val[j]!.val = partY b.val (j % 4)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨h1, h2⟩
    have hi : i.val < 4 := hi
    simp only [clmul.soft.word_loop0.body, e, bind_tc_ok, lift]
    step with shifted as ⟨m, hm⟩
    step as ⟨x', hx⟩
    step with shifted as ⟨m', hm'⟩
    step as ⟨y', hy⟩
    step with read_array as ⟨v, hv⟩
    step as ⟨i', hi'⟩
    step as ⟨y'', hy'⟩
    rw [hy, get_array _ _ (by scalar_tac), if_pos rfl] at hv
    have hv' : v.val = partY b.val i.val := by rw [hv, cast128_val, UScalar.val_and, hm']; rfl
    refine ⟨_, rfl, fun j hj => ?_, fun j hj hj' => ?_⟩
    · dsimp only
      rw [hx, get_array _ _ (by scalar_tac)]
      split
      · subst_vars; rw [cast128_val, UScalar.val_and, UScalar.val_and, hm]; rfl
      · exact h1 j (by omega)
    · dsimp only
      rw [hy', get_array _ _ (by scalar_tac), hy, get_array _ _ (by scalar_tac), ← hv]
      split
      · rw [hv', show j % 4 = i.val by omega]
      · split
        · rw [hv', show j % 4 = i.val by omega]
        · exact h2 j hj (by omega)
  · rintro it it' ⟨x, y⟩ e ⟨h1, h2⟩
    simp only [clmul.soft.word_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun j hj => h2 j hj (Nat.mod_lt _ (by norm_num))⟩

variable {R : Type} [CommRing R] [CharP R 2] (z : R) {a b : ℕ} {x : Array U128 4#usize} {y : Array U128 8#usize}

theorem column_spec (hx : ∀ j < 4, x.val[j]!.val = partX a j) (hy : ∀ j < 8, y.val[j]!.val = partY b (j % 4)) (r : Usize)
    (hr : r.val < 4) : clmul.soft.word_loop1_loop0 ⟨0#usize, 4#usize⟩ x y r 0#u128 ⦃ s => digits z (s.val &&& ones 32 <<< r.val) =
      ∑ i ∈ range 4, digits z (partX a i) * digits z (partY b ((r.val + 4 - i) % 4)) ⦄ := by
  unfold clmul.soft.word_loop1_loop0
  refine index_loop _ (fun k s => digits z (s.val &&& ones 32 <<< r.val) =
      ∑ i ∈ range k, digits z (partX a i) * digits z (partY b ((r.val + 4 - i) % 4))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e h
    have hi : i.val < 4 := hi
    simp only [clmul.soft.word_loop1_loop0.body, e, bind_tc_ok, lift]
    step with read_array as ⟨u, hu⟩
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    step with read_array as ⟨v, hv⟩
    have eu : u.val = partX a i.val := by rw [hu, hx _ hi]
    have ev : v.val = partY b ((r.val + 4 - i.val) % 4) := by rw [hv, hy _ (by omega), hj', hj]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_xor, Nat.and_xor_distrib_right, digits_xor, h, sum_range_succ,
      mul128 _ _ (eu ▸ partX_lt ..) (ev ▸ partY_lt ..), eu, ev, kept z a b hr hi]
  · rintro it it' s e h
    simp only [clmul.soft.word_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem columns_spec (hx : ∀ j < 4, x.val[j]!.val = partX a j) (hy : ∀ j < 8, y.val[j]!.val = partY b (j % 4)) :
    clmul.soft.word_loop1 ⟨0#usize, 4#usize⟩ x y 0#u64 0#u64 ⦃ s => digits z s.1.val + z ^ 64 * digits z s.2.val =
      ∑ r ∈ range 4, ∑ i ∈ range 4, digits z (partX a i) * digits z (partY b ((r + 4 - i) % 4)) ⦄ := by
  unfold clmul.soft.word_loop1
  refine index_loop _ (fun k s => digits z s.1.val + z ^ 64 * digits z s.2.val =
      ∑ r ∈ range k, ∑ i ∈ range 4, digits z (partX a i) * digits z (partY b ((r + 4 - i) % 4)) ∧
      ∀ r < 4, k ≤ r → s.1.val &&& mask r = 0 ∧ s.2.val &&& mask r = 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro r it it' ⟨low, high⟩ hr e ⟨h, h0⟩
    have hr : r.val < 4 := hr
    simp only [clmul.soft.word_loop1.body, e, bind_tc_ok, lift]
    step with column_spec z hx hy as ⟨s, hs⟩
    step with shifted as ⟨m, hm⟩
    step as ⟨t, ht⟩
    step with shifted as ⟨m', hm'⟩
    have apart : ∀ u v : ℕ, u &&& mask r.val = 0 → u &&& (v &&& mask r.val) = 0 := fun u v h => by
      rw [Nat.and_comm v, ← Nat.and_assoc, h, Nat.zero_and]
    have still : ∀ u v q : ℕ, q < 4 → r.val + 1 ≤ q → u &&& mask q = 0 → (u ||| v &&& mask r.val) &&& mask q = 0 := fun u v q h1 h2 h => by
      rw [Nat.and_or_distrib_right, h, Nat.and_assoc, mask_apart h2 h1]; simp
    refine ⟨_, rfl, ?_, fun q h1 h2 => ?_⟩
    · simp only [UScalar.val_or, UScalar.val_and, cast64_val, hm, hm', ht] at h ⊢
      rw [or_eq_xor (apart _ _ (h0 _ hr le_rfl).1), or_eq_xor (apart _ _ (h0 _ hr le_rfl).2), digits_xor, digits_xor, sum_range_succ,
        ← h, ← hs, ← halves z _ hr]
      ring
    · simp only [UScalar.val_or, UScalar.val_and, hm, hm']
      exact ⟨still _ _ _ h1 h2 (h0 q h1 (by omega)).1, still _ _ _ h1 h2 (h0 q h1 (by omega)).2⟩
  · rintro it it' ⟨low, high⟩ e h
    simp only [clmul.soft.word_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1⟩

theorem lows_spec (a : U64) (hy : ∀ j < 8, y.val[j]!.val = partY b (j % 4)) (low high : U64) :
    clmul.soft.word_loop2 ⟨0#usize, 4#usize⟩ a y low high ⦃ s => digits z s.1.val + z ^ 64 * digits z s.2.val =
      digits z low.val + z ^ 64 * digits z high.val + ∑ j ∈ range 4, digits z (a.val &&& 15) * digits z (partY b j) ⦄ := by
  unfold clmul.soft.word_loop2
  refine index_loop _ (fun k s => digits z s.1.val + z ^ 64 * digits z s.2.val =
      digits z low.val + z ^ 64 * digits z high.val + ∑ j ∈ range k, digits z (a.val &&& 15) * digits z (partY b j))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨lo, hi⟩ hi e h
    have hi : i.val < 4 := hi
    simp only [clmul.soft.word_loop2.body, e, bind_tc_ok, lift]
    step with read_array as ⟨v, hv⟩
    step as ⟨t, ht⟩
    have ev : v.val = partY b i.val := by rw [hv, hy _ (by omega), Nat.mod_eq_of_lt hi]
    have eu : (UScalar.cast .U128 (a &&& 15#u64)).val = a.val &&& 15 := by rw [cast128_val, UScalar.val_and]; rfl
    have lu : a.val &&& 15 < 16 := Nat.and_le_right.trans_lt (by norm_num)
    have lv := partY_lt b i.val
    have em := mul128 _ _ (eu ▸ lu.trans (by norm_num)) (ev ▸ lv)
    rw [eu, ev] at em
    refine ⟨_, rfl, ?_⟩
    simp only [UScalar.val_xor, cast64_val, ht, em, digits_xor] at h ⊢
    have small : ((a.val &&& 15) * partY b i.val) >>> 64 < 2 ^ 64 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' (lu.trans (by norm_num)) lv)
    rw [sum_range_succ, ← add_assoc, ← h, ← Gaps.low z _ _ hi, digits_split z (_ * _) 64, Nat.mod_eq_of_lt small]
    ring
  · rintro it it' ⟨lo, hi⟩ e h
    simp only [clmul.soft.word_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem word_spec (a b : U64) :
    clmul.soft.word a b ⦃ r => digits z r.1.val + z ^ 64 * digits z r.2.val = digits z a.val * digits z b.val ⦄ := by
  unfold clmul.soft.word
  step with parts_spec as ⟨x, y, hx, hy⟩
  step with columns_spec z hx hy as ⟨low, high, h⟩
  refine spec_mono (lows_spec z a hy low high) fun r hr => ?_
  rw [hr, h, all_parts z a.hBounds b.hBounds]

end Refine.SeedEngine.Proof.Gaps
