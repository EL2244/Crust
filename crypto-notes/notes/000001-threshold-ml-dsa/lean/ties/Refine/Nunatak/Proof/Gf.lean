import Refine.Nunatak.Statement.Values
import Refine.Nunatak.Proof.Clmul
import Rust.Std.Spec
/-! # The crate's arithmetic in GF(2^256) -/
noncomputable section
namespace Refine.Nunatak.Gf
open Aeneas Aeneas.Std Result Rust Aggregate.Circuit nunatak

theorem bang {α : Type} [Inhabited α] (l : List α) (i : ℕ) (h : i < l.length) : l[i] = l[i]! := (getElem!_pos l i h).symm
theorem set_bang {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (v : T) (j : ℕ) (hi : i.val < N.val) :
    (a.set i v).val[j]! = if j = i.val then v else a.val[j]! := by
  have := a.property
  split
  · subst_vars; simp_lists
  · simp_lists

/-- The root of the modulus. -/
abbrev ρ : GF := AdjoinRoot.root modulus
/-- A word as a polynomial in ρ. -/
abbrev ew {ty : UScalarTy} (x : UScalar ty) : GF := ev ρ x.val
theorem u64_lt (x : U64) : x.val < 2 ^ 64 := x.hBounds

theorem holes64 (i : ℕ) (hi : i < 5) : Holes 64 i (field.HOLES.val[i]!).val := by
  unfold field.HOLES
  interval_cases i <;> exact holes_of _ _ _ (by decide +kernel) (by decide +kernel)
theorem holes128 (i : ℕ) (hi : i < 5) : Holes 128 i (field.CLASSES.val[i]!).val := by
  unfold field.CLASSES
  interval_cases i <;> exact holes_of _ _ _ (by decide +kernel) (by decide +kernel)
/-- The part of a word at the places i modulo 5. -/
abbrev hole (x : U64) (i : ℕ) : ℕ := x.val &&& (field.HOLES.val[i]!).val
theorem sum_holes (x : U64) : ew x = ev ρ (hole x 0) + ev ρ (hole x 1) + ev ρ (hole x 2) + ev ρ (hole x 3) + ev ρ (hole x 4) := by
  simp only [← ev_xor, ← Nat.and_xor_distrib_left]
  have : (field.HOLES.val[0]!).val ^^^ (field.HOLES.val[1]!).val ^^^ (field.HOLES.val[2]!).val ^^^
      (field.HOLES.val[3]!).val ^^^ (field.HOLES.val[4]!).val = 2 ^ 64 - 1 := by unfold field.HOLES; decide +kernel
  rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (u64_lt x)]

theorem clmul_loop0_spec (x y : U64) (xs : Std.Array U128 5#usize) (ys : Std.Array U128 10#usize) :
    field.clmul_loop0 ⟨0#usize, 5#usize⟩ x y xs ys ⦃ r =>
      ∀ i < 5, (r.1.val[i]!).val = hole x i ∧ (r.2.val[i]!).val = hole y i ∧ (r.2.val[i + 5]!).val = hole y i ⦄ := by
  unfold field.clmul_loop0
  refine index_loop _ (fun k s => ∀ i < k, (s.1.val[i]!).val = hole x i ∧ (s.2.val[i]!).val = hole y i ∧
    (s.2.val[i + 5]!).val = hole y i) _ _ _ (xs, ys) (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e h
    have hi : i.val < 5 := hi
    simp only [field.clmul_loop0.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, fun j hj => ?_⟩
    have e3 : i3.val = hole x i.val := by rw [i3_post, U64.cast_U128_val_eq, i2_post, i1_post, bang]; rfl
    have e6 : i6.val = hole y i.val := by rw [i6_post, U64.cast_U128_val_eq, i5_post, i4_post, bang]; rfl
    have e7 : i7 = i6 := by rw [i7_post, bang, ys1_post, set_bang _ _ _ _ (by scalar_tac), if_pos rfl]
    dsimp only at h ⊢
    rw [a_post, a1_post, ys1_post]
    simp only [set_bang _ i _ _ (show i.val < (5#usize).val from hi), set_bang _ i _ _ (show i.val < (10#usize).val by scalar_tac),
      set_bang _ i8 _ _ (show i8.val < (10#usize).val by scalar_tac), i8_post]
    by_cases hji : j = i.val
    · simp [hji, e3, e6, e7]
    · simpa [hji, show j ≠ i.val + 5 by omega, show j + 5 ≠ i.val by omega] using h j (by omega)
  · rintro it it' ⟨a, b⟩ e h
    simp only [field.clmul_loop0.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

theorem clmul_inner_spec (x y : U64) (xs : Std.Array U128 5#usize) (ys : Std.Array U128 10#usize) (r : Usize) (hr : r.val < 5)
    (h : ∀ i < 5, (xs.val[i]!).val = hole x i ∧ (ys.val[i]!).val = hole y i ∧ (ys.val[i + 5]!).val = hole y i) :
    field.clmul_loop1_loop0 ⟨0#usize, 5#usize⟩ xs ys r 0#u128 ⦃ acc => ev ρ (acc.val &&& (field.CLASSES.val[r.val]!).val) =
      ∑ i ∈ Finset.range 5, ev ρ (hole x i) * ev ρ (hole y ((r.val + 5 - i) % 5)) ⦄ := by
  unfold field.clmul_loop1_loop0
  refine index_loop _ (fun k acc => ev ρ (acc.val &&& (field.CLASSES.val[r.val]!).val) =
      ∑ i ∈ Finset.range k, ev ρ (hole x i) * ev ρ (hole y ((r.val + 5 - i) % 5))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' acc hi e hI
    have hi : i.val < 5 := hi
    simp only [field.clmul_loop1_loop0.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    have e1 : i1.val = hole x i.val := by rw [i1_post, bang, (h _ hi).1]
    have e4 : i4.val = hole y ((r.val + 5 - i.val) % 5) := by
      rw [i4_post, bang]
      by_cases h5 : i3.val < 5
      · rw [(h _ h5).2.1]; congr 1; omega
      · rw [← (h ((r.val + 5 - i.val) % 5) (by omega)).2.2]; congr 2; omega
    have lt : hole x i.val * hole y ((r.val + 5 - i.val) % 5) < 2 ^ 128 :=
      lt_of_lt_of_eq (Nat.mul_lt_mul'' (lt_of_le_of_lt Nat.and_le_left (u64_lt x))
        (lt_of_le_of_lt Nat.and_le_left (u64_lt y))) (by norm_num)
    have e5 : i5.val = hole x i.val * hole y ((r.val + 5 - i.val) % 5) := by
      rw [i5_post, core.num.U128.wrapping_mul_val_eq, e1, e4, Scalar.size_eq]; exact Nat.mod_eq_of_lt lt
    rw [Finset.sum_range_succ, ← hI, acc1_post, UScalar.val_xor, Nat.and_xor_distrib_right, ev_xor, e5,
      part_mul ρ (u64_lt x) (u64_lt y) hi (Nat.mod_lt _ (by norm_num)) (holes64 _ hi) (holes64 _ (Nat.mod_lt _ (by norm_num)))
        (by rw [show (i.val + (r.val + 5 - i.val) % 5) % 5 = r.val by omega]; exact holes128 _ hr)]
  · intro it it' acc e h
    simp only [field.clmul_loop1_loop0.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

@[step] theorem clmul_spec (x y : U64) : field.clmul x y ⦃ z => ew z = ew x * ew y ⦄ := by
  unfold field.clmul
  refine WP.spec_bind (clmul_loop0_spec x y _ _) ?_
  rintro ⟨xs, ys⟩ h
  dsimp only at h ⊢
  unfold field.clmul_loop1
  refine index_loop _ (fun k z => (∀ p, z.val.testBit p = true → p % 5 < k) ∧ ew z =
      ∑ r ∈ Finset.range k, ∑ i ∈ Finset.range 5, ev ρ (hole x i) * ev ρ (hole y ((r + 5 - i) % 5))) _ _ _ _
    (by simp) (by simp [ew]) ?_ ?_
  · intro r it it' z hr e hI
    have hr : r.val < 5 := hr
    simp only [field.clmul_loop1.body, e, bind_tc_ok]
    step with clmul_inner_spec x y xs ys r hr h as ⟨acc, hacc⟩
    step*
    have e1 : i1.val = acc.val &&& (field.CLASSES.val[r.val]!).val := by rw [i1_post, i_post, bang]; rfl
    have b1 : ∀ p, i1.val.testBit p = true → p % 5 = r.val := fun p hp => by
      rw [e1, Nat.testBit_and, holes128 _ hr] at hp; simp at hp; exact hp.2.2
    have e2 : z1.val = z.val ^^^ i1.val := by
      rw [z1_post, UScalar.val_or]
      refine Nat.eq_of_testBit_eq fun p => ?_
      have a1 := hI.1 p; have a2 := b1 p
      rw [Nat.testBit_or, Nat.testBit_xor]
      revert a1 a2
      cases z.val.testBit p <;> cases i1.val.testBit p <;> simp
      omega
    refine ⟨_, rfl, fun p hp => ?_, ?_⟩
    · have a1 := hI.1 p; have a2 := b1 p
      rw [e2, Nat.testBit_xor] at hp
      revert a1 a2 hp
      cases z.val.testBit p <;> cases i1.val.testBit p <;> simp <;> omega
    · rw [Finset.sum_range_succ, ← hI.2, ← hacc, ← e1, ew, e2, ev_xor]
  · intro it it' z e h
    simp only [field.clmul_loop1.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h.2, sum_holes x, sum_holes y]
    simp only [show (5#usize).val = 5 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num only
    ring

theorem two_zero : (2 : GF) = 0 := CharTwo.two_eq_zero
theorem ew_xor {ty} (a b : UScalar ty) : ev ρ (a ^^^ b).val = ew a + ew b := by rw [UScalar.val_xor, ev_xor]
/-- The first n words of a list, low word first, as a polynomial in ρ. -/
def wsum (n : ℕ) (l : List U64) : GF := ∑ j ∈ Finset.range n, ρ ^ (64 * j) * ew l[j]!
theorem wsum_set {N : Usize} (n : ℕ) (a : Std.Array U64 N) (i : Usize) (v : U64) (d : GF) (hi : i.val < n) (hN : i.val < N.val)
    (hv : ew v = ew a.val[i.val]! + d) : wsum n (a.set i v).val = wsum n a.val + ρ ^ (64 * i.val) * d := by
  have : ∀ j ∈ Finset.range n, ρ ^ (64 * j) * ew (a.set i v).val[j]! =
      ρ ^ (64 * j) * ew a.val[j]! + if j = i.val then ρ ^ (64 * i.val) * d else 0 := fun j _ => by
    rw [set_bang _ _ _ _ hN]
    split
    · subst_vars; rw [hv]; ring
    · simp
  rw [wsum, Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' , if_pos (Finset.mem_range.2 hi)]; rfl
theorem wsum4 (l : List U64) : wsum 4 l = ew l[0]! + ρ ^ 64 * ew l[1]! + ρ ^ 128 * ew l[2]! + ρ ^ 192 * ew l[3]! := by
  simp [wsum, Finset.sum_range_succ]
theorem halves (z : U128) : ew z = ew (UScalar.cast .U64 z) + ρ ^ 64 * ev ρ (z.val >>> 64 % 2 ^ 64) := by
  have : z.val < 2 ^ 128 := z.hBounds
  rw [ew, ev_split ρ _ 64, ew, UScalar.cast_val_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (a := z.val / 2 ^ 64) (by omega)]
  rfl

@[step] theorem clmul2_spec (a0 a1 b0 b1 : U64) :
    field.clmul2 a0 a1 b0 b1 ⦃ r => wsum 4 r.val = (ew a0 + ρ ^ 64 * ew a1) * (ew b0 + ρ ^ 64 * ew b1) ⦄ := by
  unfold field.clmul2
  step*
  have c (u v : U128) (w : U64) (h : v.val = u.val >>> 64) (h' : w = UScalar.cast .U64 v) :
      ew u = ew (UScalar.cast .U64 u) + ρ ^ 64 * ew w := by
    have : w.val = u.val >>> 64 % 2 ^ 64 := by rw [h', UScalar.cast_val_eq, h]; rfl
    rw [halves u, ← this]
  have h1 := c _ _ _ i5_post i6_post
  have h2 := c _ _ _ i10_post i11_post
  have h3 := c _ _ _ i13_post i14_post
  rw [← i4_post] at h1; rw [← i7_post] at h2; rw [← i9_post] at h3
  have e8 : ew i8 = ew i6 + ew i7 := by rw [ew, i8_post, ew_xor]
  have e12 : ew i12 = ew i9 + ew i11 := by rw [ew, i12_post, ew_xor]
  have em : ew mid = ew i2 + ew lo + ew hi := by rw [ew, mid_post, ew_xor, ew, i3_post, ew_xor]
  have ei : ew i = ew a0 + ew a1 := by rw [ew, i_post, ew_xor]
  have ei1 : ew i1 = ew b0 + ew b1 := by rw [ew, i1_post, ew_xor]
  rw [wsum4]
  show ew i4 + ρ ^ 64 * ew i8 + ρ ^ 128 * ew i12 + ρ ^ 192 * ew i14 = _
  rw [ei, ei1] at i2_post
  linear_combination ρ ^ 64 * e8 + ρ ^ 128 * e12 - h1 - ρ ^ 64 * h2 - ρ ^ 128 * h3 + lo_post + ρ ^ 128 * hi_post +
    ρ ^ 64 * (em + i2_post + lo_post + hi_post) + ρ ^ 64 * (ew a0 * ew b0 + ew a1 * ew b1) * two_zero

@[step] theorem clmul4_loop0_spec (lo hi mid : Std.Array U64 4#usize) :
    field.clmul4_loop0 ⟨0#usize, 4#usize⟩ lo hi mid ⦃ r => wsum 4 r.val = wsum 4 mid.val + wsum 4 lo.val + wsum 4 hi.val ⦄ := by
  unfold field.clmul4_loop0
  refine index_loop _ (fun k r => wsum 4 r.val = wsum 4 mid.val + wsum k lo.val + wsum k hi.val) _ _ _ _
    (by simp) (by simp [wsum]) ?_ ?_
  · intro i it it' z hi e hI
    have hi : i.val < 4 := hi
    simp only [field.clmul4_loop0.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    rw [a_post, wsum_set 4 z i i5 (ew i1 + ew i2) hi hi (by rw [ew, i5_post, ew_xor, i4_post, bang, ← ew_xor i1, ← i3_post]), hI,
      i1_post, i2_post, bang, bang]
    simp only [wsum, Finset.sum_range_succ _ i.val]; ring
  · intro it it' z e h
    simp only [field.clmul4_loop0.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

@[step] theorem clmul4_loop1_spec (lo hi mid : Std.Array U64 4#usize) (z : Std.Array U64 8#usize) :
    field.clmul4_loop1 ⟨0#usize, 4#usize⟩ lo hi mid z ⦃ r =>
      wsum 8 r.val = wsum 8 z.val + wsum 4 lo.val + ρ ^ 128 * wsum 4 mid.val + ρ ^ 256 * wsum 4 hi.val ⦄ := by
  unfold field.clmul4_loop1
  refine index_loop _ (fun k r => wsum 8 r.val = wsum 8 z.val + wsum k lo.val + ρ ^ 128 * wsum k mid.val +
    ρ ^ 256 * wsum k hi.val) _ _ _ _ (by simp) (by simp [wsum]) ?_ ?_
  · intro i it it' x hi e hI
    have hi : i.val < 4 := hi
    simp only [field.clmul4_loop1.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    rw [a_post, wsum_set 8 z2 i9 i11 (ew i8) (by omega) (by scalar_tac) (by rw [ew, i11_post, ew_xor, i10_post, bang]),
      z2_post, wsum_set 8 z1 i5 i7 (ew i4) (by omega) (by scalar_tac) (by rw [ew, i7_post, ew_xor, i6_post, bang]),
      z1_post, wsum_set 8 x i i3 (ew i1) (by omega) (by scalar_tac) (by rw [ew, i3_post, ew_xor, i2_post, bang]), hI,
      i1_post, i4_post, i8_post, bang, bang, bang, i5_post, i9_post]
    simp only [wsum, Finset.sum_range_succ _ i.val]; ring
  · intro it it' z e h
    simp only [field.clmul4_loop1.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

@[step] theorem clmul4_spec (a b : Std.Array U64 4#usize) :
    field.clmul4 a b ⦃ r => wsum 8 r.val = wsum 4 a.val * wsum 4 b.val ⦄ := by
  unfold field.clmul4
  step*
  have z0 : wsum 8 (Array.repeat 8#usize 0#u64).val = 0 := by simp [wsum, Finset.sum_range_succ, ew]
  have x (u v w : U64) (h : w.val = (u ^^^ v).val) : ew w = ew u + ew v := by rw [ew, h, ew_xor]
  rw [x _ _ _ i10_post, x _ _ _ i13_post, x _ _ _ i16_post, x _ _ _ i19_post] at mid_post
  simp only [bang] at *
  subst_vars
  rw [r_post, z0, mid1_post, mid_post, lo_post, hi_post, wsum4 a.val, wsum4 b.val]
  linear_combination ρ ^ 128 * ((ew a.val[0]! + ρ ^ 64 * ew a.val[1]!) * (ew b.val[0]! + ρ ^ 64 * ew b.val[1]!) +
    (ew a.val[2]! + ρ ^ 64 * ew a.val[3]!) * (ew b.val[2]! + ρ ^ 64 * ew b.val[3]!)) * two_zero

theorem root_pow : ρ ^ 256 = 1 + ρ ^ 2 + ρ ^ 5 + ρ ^ 10 := by
  have h : AdjoinRoot.mk modulus modulus = 0 := AdjoinRoot.mk_self
  conv at h => lhs; rhs; unfold modulus
  simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  linear_combination h - (1 + ρ ^ 2 + ρ ^ 5 + ρ ^ 10) * two_zero
theorem shifted (t u v : U64) (s : ℕ) (hs : s ≤ 64) (hu : u.val = t.val <<< s % U64.size) (hv : v.val = t.val >>> (64 - s)) :
    ρ ^ s * ew t = ew u + ρ ^ 64 * ew v := by
  have : t.val <<< s / 2 ^ 64 = t.val >>> (64 - s) := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s by rw [← pow_add]; congr 1; omega,
      Nat.mul_div_mul_right _ _ (Nat.two_pow_pos s)]
  rw [ew, ← ev_shiftLeft, ev_split ρ _ 64, this, ew, ew, hu, hv, U64.size, U64.numBits]; rfl

@[step] theorem reduce_spec (h : Std.Array U64 8#usize) : field.reduce h ⦃ r => wsum 4 r.val = wsum 8 h.val ⦄ := by
  unfold field.reduce
  have loop : field.reduce_loop ⟨0#usize, 4#usize⟩ h ⦃ r => wsum 4 r.val = wsum 8 h.val ⦄ := by
    unfold field.reduce_loop
    refine index_loop _ (fun k r => wsum (8 - k) r.val = wsum 8 h.val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' x hi e hI
      have hi : i.val < 4 := hi
      simp only [field.reduce_loop.body, e, bind_tc_ok]
      step*
      refine ⟨_, rfl, ?_⟩
      have x2 (u v w : U64) (h : w.val = (u ^^^ v).val) : ew w = ew u + ew v := by rw [ew, h, ew_xor]
      have s2 := shifted t i1 i10 2 (by norm_num) i1_post i10_post
      have s5 := shifted t i3 i11 5 (by norm_num) i3_post i11_post
      have s10 := shifted t i5 i13 10 (by norm_num) i5_post i13_post
      obtain ⟨m, hm⟩ : ∃ m, i7.val = m := ⟨_, rfl⟩
      rw [a_post, wsum_set _ h1 i15 i17 (ew i14) (by omega) (by scalar_tac) (by rw [x2 _ _ _ i17_post, i16_post, bang]),
        h1_post, wsum_set _ x i7 i9 (ew i6) (by omega) (by scalar_tac) (by rw [x2 _ _ _ i9_post, i8_post, bang]), ← hI,
        show 8 - i.val = (8 - (i.val + 1)) + 1 by omega, wsum, wsum, Finset.sum_range_succ, x2 _ _ _ i14_post,
        x2 _ _ _ i12_post, x2 _ _ _ i6_post, x2 _ _ _ i4_post, x2 _ _ _ i2_post,
        show 8 - (i.val + 1) = k.val by omega, ← bang _ _ (by scalar_tac), ← t_post, hm, show i15.val = m + 1 by omega,
        show k.val = m + 4 by omega]
      linear_combination -ρ ^ (64 * m) * (s2 + s5 + s10) - ρ ^ (64 * m) * ew t * root_pow
    · intro it it' z e h
      simp only [field.reduce_loop.body, e, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
  step with loop as ⟨h1, e1⟩
  step*
  rw [← e1, wsum4, wsum4]
  simp only [bang] at *
  subst_vars
  rfl

/-- The number of 256 bits that four words hold. -/
def num (x : field.Gf256) : ℕ := Nat.ofDigits (2 ^ 64) (nats x.val)
theorem four (x : field.Gf256) : ∃ a b c d, x.val = [a, b, c, d] :=
  match x.val, x.property with
  | [a, b, c, d], _ => ⟨a, b, c, d, rfl⟩
theorem num_eq (x : field.Gf256) : num x = (x.val[0]!).val + 2 ^ 64 * ((x.val[1]!).val + 2 ^ 64 * ((x.val[2]!).val +
    2 ^ 64 * (x.val[3]!).val)) := by
  obtain ⟨a, b, c, d, e⟩ := four x
  simp [num, nats, Nat.ofDigits_cons, e]
theorem num_lt (x : field.Gf256) : num x < 2 ^ 256 := by
  rw [num_eq]
  have := u64_lt x.val[0]!; have := u64_lt x.val[1]!; have := u64_lt x.val[2]!; have := u64_lt x.val[3]!
  omega
theorem gf_eq (x : field.Gf256) : gf x = wsum 4 x.val := by
  rw [wsum4, gf, ← num, gfOf, ← ev_eq_sum _ _ _ (num_lt x), num_eq, ev_add_mul _ (u64_lt _), ev_add_mul _ (u64_lt _),
    ev_add_mul _ (u64_lt _)]
  ring
theorem gfCode_gf (x : field.Gf256) : gfCode (gf x) = num x := gfCode_gfOf (num_lt x)
theorem gf_injective : Function.Injective gf := fun x y h => by
  have e : num x = num y := by rw [← gfCode_gf, h, gfCode_gf]
  rw [num_eq, num_eq] at e
  have := u64_lt x.val[0]!; have := u64_lt x.val[1]!; have := u64_lt x.val[2]!
  have := u64_lt y.val[0]!; have := u64_lt y.val[1]!; have := u64_lt y.val[2]!
  obtain ⟨a, b, c, d, ex⟩ := four x
  obtain ⟨a', b', c', d', ey⟩ := four y
  refine Std.Array.ext _ _ ?_
  simp only [ex, ey, List.getElem!_cons_zero, List.getElem!_cons_succ] at *
  obtain rfl : a = a' := UScalar.eq_of_val_eq (by omega)
  obtain rfl : b = b' := UScalar.eq_of_val_eq (by omega)
  obtain rfl : c = c' := UScalar.eq_of_val_eq (by omega)
  obtain rfl : d = d' := UScalar.eq_of_val_eq (by omega)
  rfl

open field.Gf256.Insts.NunatakFieldFieldU8
@[step] theorem gf_zero_spec : zero ⦃ z => gf z = 0 ⦄ := by
  unfold zero
  simp [gf_eq, wsum4, ew]
@[step] theorem gf_add_spec (a b : field.Gf256) : add a b ⦃ z => gf z = gf a + gf b ⦄ := by
  unfold add
  step*
  have x (u v w : U64) (h : w.val = (u ^^^ v).val) : ew w = ew u + ew v := by rw [ew, h, ew_xor]
  rw [gf_eq, gf_eq, gf_eq, wsum4, wsum4, wsum4]
  show ew i2 + ρ ^ 64 * ew i5 + ρ ^ 128 * ew i8 + ρ ^ 192 * ew i11 = _
  rw [x _ _ _ i2_post, x _ _ _ i5_post, x _ _ _ i8_post, x _ _ _ i11_post]
  simp only [bang] at *
  subst_vars
  ring
@[step] theorem gf_mul_spec (a b : field.Gf256) : mul a b ⦃ z => gf z = gf a * gf b ⦄ := by
  unfold mul
  step*
  simp only [gf_eq, *]
@[step] theorem gf_is_zero_spec (a : field.Gf256) : is_zero a ⦃ r => r = true ↔ gf a = 0 ⦄ := by
  unfold is_zero
  step*
  have z : gf a = 0 ↔ num a = 0 := by
    constructor
    · intro h; rw [← gfCode_gf, h]; simpa [gfOf] using gfCode_gfOf (n := 0) (by norm_num)
    · intro h; rw [gf, ← num, h]; simp [gfOf]
  have e : i6 = 0#u64 ↔ i6.val = 0 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  rw [z, num_eq, decide_eq_true_iff, e, i6_post, UScalar.val_or, i4_post, UScalar.val_or, i2_post, UScalar.val_or]
  simp only [bang] at *
  subst_vars
  simp only [Nat.or_eq_zero_iff]
  omega

theorem number_split (x : Common.Bytes) (n : ℕ) (h : n ≤ x.length) :
    number x = number (x.take n) + 256 ^ n * number (x.drop n) := by
  conv_lhs => rw [← List.take_append_drop n x]
  rw [number, List.map_append, Nat.ofDigits_append, List.length_map, List.length_take_of_le h]; rfl
theorem le_add (m n k : ℕ) : le (m + n) k = le m k ++ le n (k / 256 ^ m) := by
  simp [le, List.range_add, Function.comp_def, pow_add, Nat.div_div_eq_div_mul]
theorem le_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [le_succ, le_succ, pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1
    exact Fin.ext (Nat.mod_mul_right_mod _ _ _)

@[step] theorem word_spec (x : Slice U8) (a : Usize) (h : a.val + 8 ≤ x.val.length) :
    field.word x a ⦃ w => w.val = number (((bytes x.val).drop a.val).take 8) ⦄ := by
  unfold field.word
  step*
  rw [u64_from_le, to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [s2_post]; scalar_tac), s2_post, s1_post,
    List.slice, i_post, Nat.add_sub_cancel_left, bytes_take, bytes_drop]
@[step] theorem gf_from_bytes_spec (x : Slice U8) (h : x.val.length = 32) :
    from_bytes x ⦃ r => ∃ y, r = some y ∧ num y = number (bytes x.val) ⦄ := by
  unfold from_bytes
  have loop (s : Std.Array U64 4#usize) : from_bytes_loop ⟨0#usize, 4#usize⟩ x s ⦃ r =>
      ∀ j < 4, (r.val[j]!).val = number (((bytes x.val).drop (8 * j)).take 8) ⦄ := by
    unfold from_bytes_loop
    refine WP.spec_mono (fill_loop _ (fun j v => v.val = number (((bytes x.val).drop (8 * j)).take 8)) _ _ s
      (by simp) (by simp) ?_ ?_) fun r hr j hj => hr.1 j (by simp) hj
    · intro i it it' y _ hi e _ _
      have hi : i.val < 4 := hi
      simp only [from_bytes_loop.body, e, bind_tc_ok]
      step*
    · intro it it' y e
      simp [from_bytes_loop.body, e]
  dsimp only
  rw [if_neg (by simp; scalar_tac)]
  step with loop as ⟨y, hy⟩
  refine ⟨_, rfl, ?_⟩
  have l : (bytes x.val).length = 32 := by simpa using h
  rw [num_eq, hy 0 (by norm_num), hy 1 (by norm_num), hy 2 (by norm_num), hy 3 (by norm_num), number_split (bytes x.val) 8 (by omega),
    number_split ((bytes x.val).drop 8) 8 (by simp; omega), List.drop_drop, number_split ((bytes x.val).drop (8 + 8)) 8 (by simp; omega),
    List.drop_drop, List.take_of_length_le (l := (bytes x.val).drop (8 * 3)) (by simp; omega)]
  norm_num
@[step] theorem gf_to_bytes_spec (a : field.Gf256) (out : Slice U8) (h : out.val.length = 32) :
    to_bytes a out ⦃ r => bytes r.val = le 32 (num a) ⦄ := by
  unfold to_bytes to_bytes_loop
  refine index_loop _ (fun k s => s.1 = a ∧ s.2.val.length = 32 ∧ (bytes s.2.val).take (8 * k) = le (8 * k) (num a)) _ _ _
    (a, out) (by simp) (by simp [h, le]) ?_ ?_
  · rintro i it it' ⟨a', o⟩ hi e ⟨rfl, hl, hI⟩
    have hi : i.val < 4 := hi
    dsimp only at hl hI
    simp only [to_bytes_loop.body, e, bind_tc_ok]
    step*
    have e2 : bytes s2.val = le 8 (num a' / 256 ^ (8 * i.val)) := by
      have : bytes s2.val = le 8 i4.val := by
        rw [s2_post, s1_post, Array.val_to_slice, a_post]; exact toLE_bytes 8 i4.bv
      rw [this, ← le_mod 8 (_ / _), i4_post, bang, num_eq]
      congr 1
      have := u64_lt a'.val[0]!; have := u64_lt a'.val[1]!; have := u64_lt a'.val[2]!; have := u64_lt a'.val[3]!
      obtain ⟨k, hk⟩ : ∃ k, i.val = k := ⟨_, rfl⟩
      rw [hk] at hi ⊢
      interval_cases k <;> omega
    have l2 : s2.val.length = 8 := by simpa using congrArg List.length e2
    have e3 : (index_mut_back s2).val = o.val.take (8 * i.val) ++ s2.val ++ o.val.drop (8 * i.val + 8) := by
      rw [s_post2, Slice.setSlice!_val, List.setSlice!, i1_post, l2, hl, min_eq_left (by omega), List.take_of_length_le l2.le]
    refine ⟨_, rfl, rfl, by rw [e3]; simp; omega, ?_⟩
    dsimp only
    rw [e3, bytes_append, bytes_append, bytes_take, hI, e2, Nat.mul_succ, le_add, List.take_left' (by simp)]
  · rintro it it' ⟨a', o⟩ e ⟨rfl, hl, hI⟩
    simp only [to_bytes_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← show (bytes o.val).take (8 * 4) = le 32 _ from hI, List.take_of_length_le (by simpa using hl.le)]

end Refine.Nunatak.Gf
