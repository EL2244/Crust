import Refine.SeedEngine.Proof.Clmul.Word
/-! # Products, reduction and squares -/
noncomputable section
namespace Refine.SeedEngine.Proof.Gaps
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset

variable {R : Type} [CommRing R] (z : R)

theorem wide_sum (l : List U64) : digits z (wide l) = ∑ j ∈ range l.length, (z ^ 64) ^ j * digits z l[j]!.val := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [wide_cons, digits_add z (show x.val < 2 ^ 64 from x.hBounds), ih, List.length_cons, sum_range_succ', mul_sum, add_comm]
    simp [pow_succ', mul_assoc]
theorem array_sum {N : Usize} (a : Array U64 N) : digits z (wide a.val) = ∑ j ∈ range N.val, (z ^ 64) ^ j * digits z a.val[j]!.val := by
  rw [wide_sum, a.property]
theorem four (a : Array U64 4#usize) : digits z (wide a.val) = digits z a.val[0]!.val + z ^ 64 * digits z a.val[1]!.val +
    (z ^ 64) ^ 2 * digits z a.val[2]!.val + (z ^ 64) ^ 3 * digits z a.val[3]!.val := by
  rw [array_sum]; simp [sum_range_succ]
theorem four_list (a b c d : U64) : digits z (wide [a, b, c, d]) = digits z a.val + z ^ 64 * digits z b.val +
    (z ^ 64) ^ 2 * digits z c.val + (z ^ 64) ^ 3 * digits z d.val := by
  rw [wide_sum]; simp [sum_range_succ]
theorem wide_zeros (N : Usize) : wide (Array.repeat N 0#u64).val = 0 := by
  rw [Array.repeat_val]
  induction N.val with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, wide_cons, ih]; rfl

variable [CharP R 2]

/-- A word added at place i. -/
theorem set_xor {N : Usize} (a : Array U64 N) (i : Usize) (h : i.val < N.val) (v : U64) :
    digits z (wide (a.set i (a.val[i.val]! ^^^ v)).val) = digits z (wide a.val) + (z ^ 64) ^ i.val * digits z v.val := by
  have e : ∀ j ∈ range N.val, (z ^ 64) ^ j * digits z (a.set i (a.val[i.val]! ^^^ v)).val[j]!.val =
      (z ^ 64) ^ j * digits z a.val[j]!.val + if j = i.val then (z ^ 64) ^ i.val * digits z v.val else 0 := fun j _ => by
    rw [get_array _ _ h]
    split
    · subst_vars; rw [UScalar.val_xor, digits_xor, mul_add]
    · simp
  rw [array_sum, array_sum, sum_congr rfl e, sum_add_distrib, sum_ite_eq', if_pos (by simpa using h)]

theorem two_spec (a0 a1 b0 b1 : U64) : clmul.soft.two a0 a1 b0 b1 ⦃ r => digits z (wide r.val) =
    (digits z a0.val + z ^ 64 * digits z a1.val) * (digits z b0.val + z ^ 64 * digits z b1.val) ⦄ := by
  unfold clmul.soft.two
  simp only [lift, bind_tc_ok]
  step with word_spec z as ⟨low, hl⟩
  step with word_spec z as ⟨high, hh⟩
  step with word_spec z as ⟨m0, m1, hm⟩
  obtain ⟨l0, l1⟩ := low
  obtain ⟨h0, h1⟩ := high
  refine (spec_ok _).2 ?_
  simp only [Array.make_val, four_list, UScalar.val_xor, digits_xor] at *
  linear_combination (1 + z ^ 64) * hl + z ^ 64 * hm + (z ^ 64 + (z ^ 64) ^ 2) * hh +
    z ^ 64 * (digits z a0.val * digits z b0.val + digits z a1.val * digits z b1.val) * (CharTwo.two_eq_zero (R := R))

theorem spread_spec (low high middle : Array U64 4#usize) (out : Array U64 8#usize) :
    clmul.soft.product_loop ⟨0#usize, 4#usize⟩ low high middle out ⦃ r => digits z (wide r.val) = digits z (wide out.val) +
      digits z (wide low.val) + (z ^ 64) ^ 2 * (digits z (wide middle.val) + digits z (wide low.val) + digits z (wide high.val)) +
      (z ^ 64) ^ 4 * digits z (wide high.val) ⦄ := by
  unfold clmul.soft.product_loop
  refine index_loop _ (fun k s => digits z (wide s.val) = digits z (wide out.val) + ∑ j ∈ range k, (z ^ 64) ^ j * (digits z low.val[j]!.val +
    (z ^ 64) ^ 2 * (digits z middle.val[j]!.val + digits z low.val[j]!.val + digits z high.val[j]!.val) +
    (z ^ 64) ^ 4 * digits z high.val[j]!.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e h
    have hi : i.val < 4 := hi
    simp only [clmul.soft.product_loop.body, e, bind_tc_ok, lift]
    step with read_array as ⟨l, hl⟩
    step with read_array as ⟨o, ho⟩
    step as ⟨s1, h1⟩
    step with read_array as ⟨m, hm⟩
    step with read_array as ⟨l', hl'⟩
    step with read_array as ⟨g, hg⟩
    step as ⟨i2, hi2⟩
    step with read_array as ⟨o2, ho2⟩
    step as ⟨s2, h2⟩
    step with read_array as ⟨g', hg'⟩
    step as ⟨i4, hi4⟩
    step with read_array as ⟨o4, ho4⟩
    step as ⟨s4, h4⟩
    refine ⟨_, rfl, ?_⟩
    rw [h4, ho4, set_xor z _ _ (by scalar_tac), h2, ho2, set_xor z _ _ (by scalar_tac), h1, ho, set_xor z _ _ (by scalar_tac), h,
      sum_range_succ, hi2, hi4, hl, hm, hl', hg, hg', UScalar.val_xor, UScalar.val_xor, digits_xor, digits_xor]
    ring
  · rintro it it' s e h
    simp only [clmul.soft.product_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h, four z low, four z high, four z middle]
    simp only [show (4#usize : Usize).val = 4 from rfl, sum_range_succ, sum_range_zero]
    ring

theorem product_spec (a b : Array U64 4#usize) :
    clmul.soft.product a b ⦃ r => digits z (wide r.val) = digits z (wide a.val) * digits z (wide b.val) ⦄ := by
  unfold clmul.soft.product
  simp only [lift, bind_tc_ok]
  iterate 4 step with read_array
  step with two_spec z as ⟨low, hl⟩
  iterate 4 step with read_array
  step with two_spec z as ⟨high, hh⟩
  iterate 8 step with read_array
  step with two_spec z as ⟨middle, hm⟩
  refine spec_mono (spread_spec z _ _ _ _) fun r hr => ?_
  subst_vars
  rw [hr, wide_zeros, four z a, four z b, hl, hh, hm]
  simp only [UScalar.val_xor, digits_xor, digits_zero]
  generalize z ^ 64 = t
  linear_combination t ^ 2 * ((digits z a.val[0]!.val + t * digits z a.val[1]!.val) * (digits z b.val[0]!.val + t * digits z b.val[1]!.val) +
    (digits z a.val[2]!.val + t * digits z a.val[3]!.val) * (digits z b.val[2]!.val + t * digits z b.val[3]!.val)) *
    (CharTwo.two_eq_zero (R := R))

theorem spread_word (t : U64) (k : I32) (h0 : 0 ≤ k.val) (h : k.val < 64) : t <<< k ⦃ r => r.val = t.val <<< k.toNat % 2 ^ 64 ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, size64]

/-- The bits that a product by x^10 + x^5 + x^2 + 1 pushes out of a word. -/
def pushed (w : U64) : R := digits z (w.val >>> 62) + digits z (w.val >>> 59) + digits z (w.val >>> 54)

theorem fold_spec (p : Array U64 8#usize) (high out carry : Array U64 4#usize) :
    clmul.reduce_loop ⟨0#usize, 4#usize⟩ p high out carry ⦃ r => ∀ j < 4, digits z r.2.val[j]!.val = pushed z high.val[j]! ∧
      digits z r.1.val[j]!.val + z ^ 64 * pushed z high.val[j]! =
        digits z p.val[j]!.val + (z ^ 10 + z ^ 5 + z ^ 2 + 1) * digits z high.val[j]!.val ⦄ := by
  unfold clmul.reduce_loop
  refine index_loop _ (fun k s => ∀ j < k, digits z s.2.val[j]!.val = pushed z high.val[j]! ∧
      digits z s.1.val[j]!.val + z ^ 64 * pushed z high.val[j]! =
        digits z p.val[j]!.val + (z ^ 10 + z ^ 5 + z ^ 2 + 1) * digits z high.val[j]!.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨o, c⟩ hi e h
    have hi : i.val < 4 := hi
    simp only [clmul.reduce_loop.body, e, bind_tc_ok, lift]
    step with read_array as ⟨t, ht⟩
    step with read_array as ⟨u, hu⟩
    step with spread_word as ⟨t2, h2⟩
    step with spread_word as ⟨t5, h5⟩
    step with spread_word as ⟨t10, h10⟩
    step as ⟨o', ho⟩
    step as ⟨s2, g2⟩
    step as ⟨s5, g5⟩
    step as ⟨s10, g10⟩
    step as ⟨c', hc⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    dsimp only
    rw [ho, hc, get_array _ _ (by scalar_tac), get_array _ _ (by scalar_tac)]
    split
    · subst j
      simp only [UScalar.val_xor, digits_xor, h2, h5, h10, g2, g5, g10, ← ht, ← hu, pushed, true_and]
    
      show _ + digits z (t.val <<< 2 % _) + digits z (t.val <<< 5 % _) + digits z (t.val <<< 10 % _) + _ = _
      linear_combination shl_shr z t.val (k := 2) (by norm_num) + shl_shr z t.val (k := 5) (by norm_num) +
        shl_shr z t.val (k := 10) (by norm_num)
    · exact h j (by omega)
  · rintro it it' ⟨o, c⟩ e h
    simp only [clmul.reduce_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem reduce_spec (h : z ^ 256 = z ^ 10 + z ^ 5 + z ^ 2 + 1) (p : Array U64 8#usize) :
    clmul.reduce p ⦃ r => digits z (wide r.val) = digits z (wide p.val) ⦄ := by
  unfold clmul.reduce
  simp only [lift, bind_tc_ok]
  iterate 2 step with read_array
  step as ⟨s2, g2⟩
  step with read_array
  step as ⟨s5, g5⟩
  step with read_array
  step as ⟨s10, g10⟩
  iterate 3 step with read_array
  step with fold_spec z as ⟨o, c, hf⟩
  iterate 7 step with read_array
  subst_vars
  have h0 := hf 0 (by norm_num)
  have h1 := hf 1 (by norm_num)
  have h2 := hf 2 (by norm_num)
  have h3 := hf 3 (by norm_num)
  have ht : (z ^ 64) ^ 4 = z ^ 10 + z ^ 5 + z ^ 2 + 1 := by rw [← pow_mul, h]
  rw [array_sum z p]
  simp only [Array.make_val, four_list, UScalar.val_xor, digits_xor, List.getElem!_cons_zero, List.getElem!_cons_succ,
    show (8#usize : Usize).val = 8 from rfl, sum_range_succ, sum_range_zero, g2, g5, g10] at *
  rw [h0.1, h1.1, h2.1]
  have e3 : pushed z p.val[7]! = digits z (p.val[7]!.val >>> 62) + digits z (p.val[7]!.val >>> 59) + digits z (p.val[7]!.val >>> 54) := rfl
  generalize z ^ 64 = t at *
  generalize z ^ 10 + z ^ 5 + z ^ 2 + 1 = ρ at *
  subst ht
  linear_combination h0.2 + t * h1.2 + t ^ 2 * h2.2 + t ^ 3 * h3.2 - t ^ 4 * e3

theorem squares_spec (a : Array U64 4#usize) (out : Array U64 8#usize) :
    clmul.soft.square_loop ⟨0#usize, 8#usize⟩ a out ⦃ r => digits z (wide r.val) = digits z (wide a.val) ^ 2 ⦄ := by
  unfold clmul.soft.square_loop
  refine spec_mono (fill_loop _ (fun j v => digits z v.val = digits z (a.val[j / 2]!.val >>> (32 * (j % 2)) % 2 ^ 32) ^ 2)
    _ _ out (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    have hi : i.val < 8 := hi
    simp only [clmul.soft.square_loop.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    step with read_array as ⟨w, hw⟩
    step as ⟨b, hb⟩
    step as ⟨s, hs⟩
    step as ⟨v, hv⟩
    step with spread_word as ⟨t16, h16⟩
    step with spread_word as ⟨t8, h8⟩
    step with spread_word as ⟨t4, h4⟩
    step with spread_word as ⟨t2, h2⟩
    step with spread_word as ⟨t1, h1⟩
    step as ⟨x', hx⟩
    refine ⟨_, ?_, by rw [hx]⟩
    have s1 := ((((((Spread.start v.val).step (k := 16) (m := 281470681808895) (by simp) (by decide)).step (k := 8)
      (m := 71777214294589695) (by simp) (by decide)).step (k := 4) (m := 1085102592571150095) (by simp) (by decide)).step (k := 2)
      (m := 3689348814741910323) (by simp) (by decide)).step (k := 1) (m := 6148914691236517205) (by simp) (by decide))
    rw [← hj, ← hw, ← hb, ← hs, ← hv]
    refine Spread.square z (UScalar.hBounds _) ?_
    simp only [UScalar.val_and, UScalar.val_or, h1, h2, h4, h8, h16]
    exact s1
  · intro it it' x e
    simp [clmul.soft.square_loop.body, e]
  · intro r h
    have h := fun j hj => h.1 j (Nat.zero_le j) hj
    have top : ∀ w : U64, w.val >>> 32 % 2 ^ 32 = w.val >>> 32 := fun w => by
      have : w.val < 2 ^ 64 := w.hBounds
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [array_sum, sum_congr rfl fun j hj => by rw [h j (by simpa using hj)], four, digits_split z a.val[0]!.val 32,
      digits_split z a.val[1]!.val 32, digits_split z a.val[2]!.val 32, digits_split z a.val[3]!.val 32]
    simp only [show (8#usize : Usize).val = 8 from rfl, sum_range_succ, sum_range_zero, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul,
      Nat.shiftRight_zero, top, CharTwo.add_sq, mul_pow]
    ring

end Refine.SeedEngine.Proof.Gaps
