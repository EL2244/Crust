import Refine.SeedEngine.Proof.Gr.Base
import Rust.SeedEngineRings.Funs.Gr
/-! # Differences and products of single elements of the Galois ring -/
noncomputable section
namespace Refine.SeedEngine.Proof.Gr
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset
open Roots (set_same set_other sget)
variable {R : Type} [CommRing R] {m : ℕ} {z : R}

@[step] theorem mask_spec (n : Usize) (h : n.val < 64) : gr.mask n ⦃ r => r.val = 2 ^ n.val - 1 ⦄ := by
  unfold gr.mask
  have lt : 2 ^ n.val < 2 ^ 64 := Nat.pow_lt_pow_right one_lt_two h
  have := Nat.two_pow_pos n.val
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ n.val := by
    rw [hi, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by simpa only [U64.size, U64.numBits, UScalarTy.numBits] using lt)]
  step as ⟨r, hr⟩
  omega

theorem el_set {l : List U64} {i : ℕ} (k : ℕ) (hi : i < l.length) (hk : i < k) (v : U64) (d : R) (h : (v.val : R) = (l[i]!).val + d) :
    el k z (l.set i v) = el k z l + d * z ^ i := by
  have : ∀ c, (((l.set i v)[c]!).val : R) * z ^ c = ((l[c]!).val : R) * z ^ c + if c = i then d * z ^ i else 0 := by
    intro c
    split
    · subst c; rw [set_same hi, h]; ring
    · rw [set_other _ (Ne.symm ‹_›), add_zero]
  simp only [el, this, sum_add_distrib, sum_ite_eq', mem_range, hk, if_true]
theorem el_succ (k : ℕ) (l : List U64) : el (k + 1) z l = el k z l + (l[k]!).val * z ^ k := sum_range_succ ..
theorem el_congr {a b : List U64} (h : ∀ c < m, ((a[c]!).val : R) = (b[c]!).val) : el m z a = el m z b :=
  sum_congr rfl fun c hc => by rw [h c (mem_range.1 hc)]
theorem el_tail {l : List U64} {k : ℕ} (hk : m ≤ k) (h : Tail m l) : el k z l = el m z l := by
  refine (sum_subset (range_subset_range.2 hk) fun c _ hc => ?_).symm
  rw [h c (by simpa using hc), Nat.cast_zero, zero_mul]
theorem repeat_zero (N : Usize) (c : ℕ) : ((Array.repeat N 0#u64).val[c]!).val = 0 := by
  by_cases h : c < N.val
  · simp [h]
  · rw [getElem!_neg _ _ (by simpa using h)]; rfl
theorem past {N : Usize} (a : Array U64 N) {c : ℕ} (h : N.val ≤ c) : (a.val[c]!).val = 0 := by
  rw [getElem!_neg _ _ (by simpa using h)]; rfl

theorem lift_words (a : U8) : gr.lift a ⦃ r => ∀ c < 8, (r.val[c]!).val = (a.val.testBit c).toNat ⦄ := by
  unfold gr.lift gr.lift_loop
  refine spec_mono (fill_loop _ (fun c (v : U64) => v.val = (a.val.testBit c).toNat) _ _ _ (by simp) (by simp) ?_ ?_) fun r h c hc => h.1 c (by simp) hc
  · rintro i it it' x - hi nx - -
    have hi : i.val < 8 := hi
    simp only [gr.lift_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨y, hy⟩
    refine ⟨w, ?_, by rw [hy]⟩
    rw [hw, UScalar.val_and, hv, hu, U8.cast_U64_val_eq]
    exact bit_val ..
  · rintro it it' x nx
    simp only [gr.lift_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
theorem lift_spec (a : U8) (h : a.val < 2 ^ m) (hm : m ≤ 8) : gr.lift a ⦃ r => Tail m r.val ∧ el m z r.val = digits z a.val ⦄ := by
  refine spec_mono (lift_words a) fun r hr => ⟨fun c hc => ?_, ?_⟩
  · by_cases c8 : c < 8
    · rw [hr c c8, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos hc))]; rfl
    · exact past r (by simpa using c8)
  · rw [digits_eq z h]
    exact sum_congr rfl fun c hc => by rw [hr c (by have := mem_range.1 hc; omega)]

theorem sub_words (a b : Array U64 8#usize) :
    gr.sub a b ⦃ r => ∀ c < 8, r.val[c]! = core.num.U64.wrapping_sub a.val[c]! b.val[c]! ⦄ := by
  unfold gr.sub gr.sub_loop
  refine spec_mono (fill_loop _ (fun c (v : U64) => v = core.num.U64.wrapping_sub a.val[c]! b.val[c]!) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r h c hc => h.1 c (by simp) hc
  · rintro i it it' x - hi nx - -
    have hi : i.val < 8 := hi
    simp only [gr.sub_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget a i hi, aget b i hi, lift]
    step as ⟨y, hy⟩
    rw [hy]
  · rintro it it' x nx
    simp only [gr.sub_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
theorem sub_spec (two : (2 : R) ^ 64 = 0) (hm : m ≤ 8) (a b : Array U64 8#usize) :
    gr.sub a b ⦃ r => el m z r.val = el m z a.val - el m z b.val ⦄ := by
  refine spec_mono (sub_words a b) fun r hr => ?_
  rw [el, el, el, ← sum_sub_distrib]
  exact sum_congr rfl fun c hc => by rw [hr c (by have := mem_range.1 hc; omega), sub64 two, sub_mul]

/-- A bit of the low terms, as the code reads it. -/
theorem low_bit {e : small.Small} (h : IsSmall e m) (c : Usize) {u v w : U64} (hu : u = UScalar.cast .U64 e.low) (hv : v.val = u.val >>> c.val)
    (hw : w.val = (v &&& 1#u64).val) : w.val = ((lowTerms m).testBit c.val).toNat := by
  rw [hw, UScalar.val_and, hv, hu, U8.cast_U64_val_eq, h.2.2]
  exact bit_val ..

theorem sub_low_spec (two : (2 : R) ^ 64 = 0) {e : small.Small} (h : IsSmall e m) (s : Slice U64) (top : U64) (hs : m ≤ s.val.length) :
    gr.sub_low e s top ⦃ r => r.val.length = s.val.length ∧ ∀ j, ((r.val[j]!).val : R) =
      (s.val[j]!).val - if j < m then (top.val : R) * ((lowTerms m).testBit j).toNat else 0 ⦄ := by
  have hb := h.1.bounds
  have hm := h.2.1
  unfold gr.sub_low gr.sub_low_loop
  refine index_loop _ (fun k r => r.val.length = s.val.length ∧ ∀ j, ((r.val[j]!).val : R) =
      (s.val[j]!).val - if j < k then (top.val : R) * ((lowTerms m).testBit j).toNat else 0) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro c it it' x hc nx ⟨l, p⟩
    simp only [gr.sub_low_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget x c (by omega)]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    have := low_bit h c hu hv hw
    simp only [lift, bind_tc_ok]
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, l], fun j => ?_⟩
    rw [hy, Slice.set_val_eq]
    by_cases d : c.val = j
    · subst d
      rw [set_same (by omega), sub64 two, mul64 two, p, this, if_neg (by omega), if_pos (by omega), sub_zero]
    · rw [set_other _ d, p]
      simp only [show j < c.val + 1 ↔ j < c.val by omega]
  · rintro it it' x nx hx
    simp only [gr.sub_low_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ hx⟩

/-- Taking the top word t away by the modulus keeps the element. -/
theorem lower_step (hz : Root m z) (hm : Degree m) {l l' : List U64} {s : ℕ}
    (h : ∀ j, ((l'[j]!).val : R) = (l[j]!).val - if s ≤ j ∧ j - s < m then ((l[s + m]!).val : R) * ((lowTerms m).testBit (j - s)).toNat else 0) :
    el (s + m) z l' = el (s + m + 1) z l := by
  rw [el, el, sum_range_succ, pow_add, hz.top hm]
  simp only [h, sub_mul, sum_sub_distrib]
  rw [sub_eq_add_neg]
  congr 1
  rw [sum_range_add, sum_eq_zero fun j hj => by rw [if_neg (by have := mem_range.1 hj; omega), zero_mul], zero_add, mul_neg, mul_neg, mul_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun c hc => ?_
  rw [if_pos ⟨by omega, by have := mem_range.1 hc; omega⟩, Nat.add_sub_cancel_left, pow_add]; ring

theorem row_spec (two : (2 : R) ^ 64 = 0) (hm : m ≤ 8) (n : Usize) (hn : n.val = m) (a b : Array U64 8#usize) (w : Array U64 15#usize) (c : Usize)
    (hc : c.val < m) : gr.mul_loop0_loop0 ⟨0#usize, n⟩ a b w c ⦃ r => (∀ j, 2 * m - 1 ≤ j → r.val[j]! = w.val[j]!) ∧
      el 15 z r.val = el 15 z w.val + (a.val[c.val]!).val * z ^ c.val * el m z b.val ⦄ := by
  unfold gr.mul_loop0_loop0
  refine index_loop _ (fun k r => (∀ j, 2 * m - 1 ≤ j → r.val[j]! = w.val[j]!) ∧
      el 15 z r.val = el 15 z w.val + (a.val[c.val]!).val * z ^ c.val * el k z b.val) _ _ _ _ (by simp) ⟨fun _ _ => rfl, by simp [el]⟩ ?_ ?_
  · rintro d it it' x hd nx ⟨t, p⟩
    simp only [gr.mul_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget a c (by show _ < 8; omega), aget b d (by show _ < 8; omega)]
    step as ⟨i, hi⟩
    simp only [aget x i (by show _ < 15; omega), lift, bind_tc_ok]
    step as ⟨i', hi'⟩
    step as ⟨y, hy⟩
    have xl : x.val.length = 15 := x.property
    refine ⟨_, rfl, fun j hj => ?_, ?_⟩
    · rw [hy, Array.set_val_eq, set_other _ (by omega), t j hj]
    · rw [hy, Array.set_val_eq, hi', el_set 15 (by omega) (by omega) _ _ (by rw [add64 two, mul64 two, hi]), p]
      rw [el_succ d.val, pow_add]; ring
  · rintro it it' x nx hx
    simp only [gr.mul_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hx⟩

theorem mul_spec (hz : Root m z) {e : small.Small} (h : IsSmall e m) (a b : Array U64 8#usize) :
    gr.mul e a b ⦃ r => Tail m r.val ∧ el m z r.val = el m z a.val * el m z b.val ⦄ := by
  have hb := h.1.bounds
  have hm := h.2.1
  unfold gr.mul gr.mul_loop0 gr.mul_loop1
  refine spec_bind (index_loop _ (fun k (r : Array U64 15#usize) => Tail (2 * m - 1) r.val ∧ el 15 z r.val = el k z a.val * el m z b.val)
    (fun r => Tail (2 * m - 1) r.val ∧ el 15 z r.val = el m z a.val * el m z b.val) _ _ _ (by simp)
    ⟨fun c _ => repeat_zero .., by simp only [el, repeat_zero]; simp⟩ ?_ ?_) fun w1 ⟨t1, p1⟩ => ?_
  · rintro c it it' x hc nx ⟨t, p⟩
    simp only [gr.mul_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (row_spec (z := z) hz.two hb.2.1 _ hm a b x c (by omega)) fun y ⟨u, v⟩ => (spec_ok _).2 ⟨_, rfl, fun j hj => ?_, ?_⟩
    · rw [u j hj, t j hj]
    · rw [v, p, el_succ c.val]; ring
  · rintro it it' x nx hx
    simp only [gr.mul_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ hx⟩
  rw [el_tail (by omega) t1] at p1
  step as ⟨n, hn⟩
  refine spec_bind (index_loop _ (fun k (r : Array U64 15#usize) => el (2 * m - 1 - k) z r.val = el m z a.val * el m z b.val)
    (fun r => el m z r.val = el m z a.val * el m z b.val) _ _ _ (by simp) p1 ?_ ?_) fun w2 p2 => ?_
  · rintro k it it' x hk nx p
    simp only [gr.mul_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    simp only [aget x i4 (by show _ < 15; omega), bind_tc_ok]
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨s, back, hs, hl, hback⟩
    have xl : x.val.length = 15 := x.property
    have sl : s.val.length = 15 - i6.val := by rw [hs, List.length_drop, xl]
    refine spec_bind (sub_low_spec (R := R) hz.two h s _ (by omega)) fun r ⟨rl, q⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← p, show 2 * m - 1 - (k.val + 1) = i6.val + m by omega, show 2 * m - 1 - k.val = i6.val + m + 1 by omega]
    refine lower_step hz h.1 fun j => ?_
    rw [hback, show i6.val + m = i4.val by omega]
    by_cases c : j < i6.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ c, if_neg (by omega), sub_zero]
    by_cases d : j < 15
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), q, hs, List.getElem!_drop, show i6.val + (j - i6.val) = j by omega]
      simp only [show i6.val ≤ j by omega, true_and]
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), if_neg (by omega), sub_zero]
  · rintro it it' x nx hx
    simp only [gr.mul_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show 2 * m - 1 - n.val = m by omega] at hx⟩
  step as ⟨x, back, hx, hl, hback⟩
  step as ⟨y, hy, hl'⟩
  have : x.length = y.length := hl.trans hl'.symm
  step as ⟨s, hs⟩
  have yl : y.val.length = m := hm ▸ hl'
  have wl : w2.val.length = 15 := w2.property
  refine ⟨fun c hc => ?_, ?_⟩
  · rw [hback, hs, List.getElem!_setSlice!_suffix _ _ _ _ (by omega), repeat_zero]
  · rw [← p2, hback, hs]
    refine el_congr fun c hc => ?_
    rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), hy, List.getElem!_slice _ _ _ _ (by simp; omega)]
    simp

end Refine.SeedEngine.Proof.Gr
