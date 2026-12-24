import Refine.MoulinHelped.Core.Proof.Fips.Bits
import Refine.MoulinHelped.Core.Proof.Fips.BitsRead
/-! # len and fits on vectors of any form -/
noncomputable section
namespace Refine.Helped.Bits
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core ControlFlow
open Common (Bytes)

theorem FitsAll.length : ∀ {l y}, FitsAll l y → y.length = lenAll l
  | [], _, h => by rw [h]; rfl
  | v :: l, y, h => by
    have a := h.1.1
    have b := h.2.length
    simp only [lenAll, List.map_cons, List.sum_cons, List.length_take, List.length_drop] at *
    omega
theorem taken_range (b n : ℕ) (y : Bytes) : taken b n y = (List.range n).map fun i => win (num y) (b * i) b :=
  List.ext_getElem (by simp) fun k _ _ => by simp [taken]

theorem wrap_lt {t z m p a b c : ℕ} (ht : t = m - 1) (h1 : 1 ≤ m) (hm : m ≤ p) (hz : z < p) (hp : p ≤ a) (hb : b = 2 * a) (hc : c = 4 * a) :
    (t + (c - z)) % c < b ↔ z < m := by
  by_cases h : z < m
  · rw [show t + (c - z) = c + (t - z) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem over_spec (v : pack.Vector) (y : Slice U8) (hs : Sane v) (h0 : v.modulus.val ≠ 0) (hl : y.val.length = lenOf v) :
    v.«over» y ⦃ r => r.val < 2 ^ 63 ↔ ∀ x ∈ taken v.bits.val v.count.val (Rust.bytes y.val), x < v.modulus.val ⦄ := by
  obtain ⟨-, h2, fits⟩ := hs
  obtain ⟨hb, hm⟩ := h2 h0
  have p62 := Nat.pow_le_pow_right two_pos hb
  unfold pack.Vector.«over»
  refine spec_bind (reader_new (num (Rust.bytes y.val))) fun r hr => ?_
  step as ⟨t, ht⟩
  unfold pack.Vector.over_loop
  rw [taken_range]
  refine loop.spec_decr_nat (fun s => v.count.val - s.2.2.val) (fun s => s.2.2.val ≤ v.count.val ∧
    ReaderIs (num (Rust.bytes y.val)) (v.bits.val * s.2.2.val) s.1 ∧ (s.2.1.val < 2 ^ 63 ↔
      ∀ x ∈ (List.range s.2.2.val).map fun i => win (num (Rust.bytes y.val)) (v.bits.val * i) v.bits.val, x < v.modulus.val)) _ _ _ ?_
    ⟨by simp, hr, by simp⟩
  rintro ⟨r, o, i⟩ ⟨a1, a2, a3⟩
  unfold pack.Vector.over_loop.body
  dsimp only at *
  by_cases hi : i < v.count
  · have hi' : i.val < v.count.val := hi
    have hm' : v.bits.val * i.val ≤ v.count.val * v.bits.val := by rw [Nat.mul_comm v.count.val]; exact Nat.mul_le_mul_left _ hi'.le
    rw [if_pos hi]
    refine spec_bind (take_spec y a2 v.bits (by omega) (by unfold lenOf at hl; omega) (by omega)) ?_
    rintro ⟨z, r'⟩ ⟨h1, h2⟩
    step as ⟨d, hd⟩
    step as ⟨o', ho, _⟩
    step as ⟨i', ei⟩
    refine ⟨by omega, by rw [ei, Nat.mul_succ]; exact h2, ?_, by omega⟩
    have lz : z.val < 2 ^ v.bits.val := (show z.val = _ from h1) ▸ win_lt ..
    have ed : d.val < 2 ^ 63 ↔ z.val < v.modulus.val := by
      rw [hd, core.num.U64.wrapping_sub_val_eq]
      simp only [UScalar.size, UScalarTy.numBits]
      exact wrap_lt ht (Nat.pos_of_ne_zero h0) hm lz p62 (by norm_num) (by norm_num)
    rw [ei, List.range_succ, List.map_append, ho, UScalar.val_or]
    simp only [List.mem_append, or_imp, forall_and, List.map_cons, List.map_nil, List.mem_singleton, forall_eq, ← a3,
      ← show z.val = _ from h1, ← ed]
    exact ⟨fun h => ⟨Nat.left_le_or.trans_lt h, Nat.right_le_or.trans_lt h⟩, fun h => Nat.or_lt_two_pow h.1 h.2⟩
  · have e : i.val = v.count.val := by scalar_tac
    simp only [hi, if_false, spec_ok]
    rwa [e] at a3

/-- holds tests the unused bits and the ranges. -/
theorem holds_spec (v : pack.Vector) (b : Slice U8) (hs : Sane v) (hb : b.val.length = lenOf v) :
    v.holds b ⦃ r => r = true ↔ Held v (Rust.bytes b.val) ⦄ := by
  obtain ⟨s1, s2, s3⟩ := id hs
  unfold pack.Vector.holds
  step as ⟨i, hi⟩
  have ei : i.val = v.bits.val := by scalar_tac
  step as ⟨k, hk⟩
  step as ⟨u, hu⟩
  refine spec_bind (Pₘ := fun r => r = true ↔ v.modulus.val = 0 ∨ v.modulus.val = 2 ^ v.bits.val) ?_ fun free hf => ?_
  · split
    · simp_all
    · step as ⟨m, hm⟩
      step as ⟨o, ho, _⟩
      rw [size128, shift_fits (a := 1) (by simp) (by omega), Nat.shiftLeft_eq] at ho
      have : v.modulus.val ≠ 0 := by scalar_tac
      simp only [decide_eq_true_eq, this, false_or, UScalar.eq_equiv, ho]
      scalar_tac
  have hc := closed_iff (k := v.count.val * v.bits.val) (y := Rust.bytes b.val) (by simpa [lenOf] using hb)
  refine spec_bind (Pₘ := fun r => r = true ↔ num (Rust.bytes b.val) < 2 ^ (v.count.val * v.bits.val)) ?_ fun closed hcl => ?_
  · rw [hc, ← ei, ← hk, ← hu]
    split
    · simp_all
    · have hu0 : u.val ≠ 0 := by scalar_tac
      step as ⟨e, he⟩
      split
      · simp_all [Rust.bytes]
      · have hne : b.val ≠ [] := fun e0 => by simp_all
        have := List.length_pos_iff.2 hne
        step as ⟨j, hj⟩
        step as ⟨x, hx⟩
        step as ⟨y, hy, _⟩
        have e : j.val = b.val.length - 1 := by scalar_tac
        simp only [decide_eq_true_eq, UScalar.eq_equiv, hy, Nat.shiftRight_eq_div_pow, hx]
        have hj' : b.val.length - 1 < b.val.length := by omega
        simp [hu0, hne, Rust.bytes, List.getD_eq_getElem?_getD, e, hj']
  simp only [Held, Rust.bytes_length, hb, true_and, ← hcl]
  split
  · split
    · rename_i h1 h2
      simp only [spec_ok, true_iff]
      refine ⟨h1, fun h0 y hy => ?_⟩
      rw [(hf.1 h2).resolve_left h0]; exact taken_lt y hy
    · rename_i h1 h2
      have h0 : v.modulus.val ≠ 0 := fun e => h2 (hf.2 (.inl e))
      refine spec_bind (over_spec v b hs h0 hb) fun o ho => ?_
      simp only [black_box_eq, bind_tc_ok]
      step as ⟨t, ht, _⟩
      simp only [decide_eq_true_eq, UScalar.eq_equiv, ht, Nat.shiftRight_eq_div_pow, h1, true_and, h0, ne_eq, not_false_eq_true,
        forall_true_left, ← ho]
      exact Nat.div_eq_zero_iff_lt (by positivity)
  · simp_all

theorem lenAll_take_le (l : List pack.Vector) (k : ℕ) : lenAll (l.take k) ≤ lenAll l := by
  conv_rhs => rw [← List.take_append_drop k l]
  simp only [lenAll, List.map_append, List.sum_append]; omega
theorem lenAll_take_succ {l : List pack.Vector} {k : ℕ} (h : k < l.length) : lenAll (l.take (k + 1)) = lenAll (l.take k) + lenOf l[k] := by
  rw [List.take_succ_eq_append_getElem h, lenAll, List.map_append, List.sum_append]; simp [lenAll]
/-- len adds the lengths of the vectors. -/
theorem wire_len_spec (l : Slice pack.Vector) (hs : ∀ v ∈ l.val, v.count.val * v.bits.val ≤ Usize.max) (h : lenAll l.val ≤ Usize.max) :
    pack.len l ⦃ r => r.val = lenAll l.val ⦄ := by
  unfold pack.len pack.len_loop
  refine loop.spec_decr_nat (fun s => l.val.length - s.2.val) (fun s => s.2.val ≤ l.val.length ∧ s.1.val = lenAll (l.val.take s.2.val))
    _ _ _ ?_ ⟨by simp, rfl⟩
  rintro ⟨s, i⟩ ⟨a1, a2⟩
  unfold pack.len_loop.body
  dsimp only at *
  by_cases hi : i.val < l.val.length
  · have e := lenAll_take_succ hi
    have := lenAll_take_le l.val (i.val + 1)
    rw [if_pos (by scalar_tac)]
    step as ⟨v, hv⟩
    rw [← hv] at e
    refine spec_bind (len_spec v (hs v (hv ▸ List.getElem_mem _))) fun n (hn : _ = lenOf v) => ?_
    step as ⟨s', hs'⟩
    step as ⟨i', hi'⟩
    exact ⟨by omega, by rw [hi']; omega, by omega⟩
  · rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 (by rwa [List.take_of_length_le (by omega)] at a2)
/-- fits tests the length and each vector in its place. -/
theorem fits_spec (l : Slice pack.Vector) (b : Slice U8) (hs : ∀ v ∈ l.val, Sane v) (h : lenAll l.val ≤ Usize.max) :
    pack.fits l b ⦃ r => r = true ↔ FitsAll l.val (Rust.bytes b.val) ⦄ := by
  unfold pack.fits
  refine spec_bind (wire_len_spec l (fun v hv => by have := (hs v hv).2.2; omega) h) fun n hn => ?_
  unfold pack.fits_loop
  refine loop.spec_decr_nat (fun s => l.val.length - s.2.2.val) (fun s => s.2.2.val ≤ l.val.length ∧
    s.2.1.val = lenAll (l.val.take s.2.2.val) ∧ (s.1 = true → b.val.length = n.val) ∧
    (FitsAll l.val (Rust.bytes b.val) ↔ s.1 = true ∧ FitsAll (l.val.drop s.2.2.val) ((Rust.bytes b.val).drop s.2.1.val)))
    _ _ _ ?_ ⟨by simp, rfl, by scalar_tac, ?_⟩
  · rintro ⟨ok, a, i⟩ ⟨a1, a2, a3, a4⟩
    unfold pack.fits_loop.body
    dsimp only at *
    cases ok
    · simpa using a4
    · have a3' := a3 rfl
      simp only [true_and, if_true] at *
      by_cases hi : i.val < l.val.length
      · have e := lenAll_take_succ hi
        have := lenAll_take_le l.val (i.val + 1)
        rw [List.drop_eq_getElem_cons hi] at a4
        rw [if_pos (by scalar_tac)]
        step as ⟨v, hv⟩
        rw [← hv] at e
        have sane := hs v (hv ▸ List.getElem_mem _)
        refine spec_bind (len_spec v (by have := sane.2.2; omega)) fun m (hm : _ = lenOf v) => ?_
        step as ⟨z, hz⟩
        step as ⟨v', hv'⟩
        step as ⟨s, hs1, hs2⟩
        obtain rfl : v = v' := hv.trans hv'.symm
        refine spec_bind (holds_spec v s sane (by scalar_tac)) fun r hr => ?_
        step as ⟨i', hi'⟩
        refine ⟨by omega, by rw [hi']; omega, fun _ => a3 trivial, ?_, by omega⟩
        rw [a4, FitsAll, hr, hs1, ← hv, hi', List.drop_drop, hz, hm, List.slice, Rust.bytes_take, Rust.bytes_drop, Nat.add_sub_cancel_left]
      · rw [if_neg (by scalar_tac)]
        rw [List.take_of_length_le (by omega)] at a2
        rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by simp; omega)] at a4
        simp [a4, FitsAll]
  · refine (iff_and_self.2 fun hf => ?_ : _ ↔ _ ∧ FitsAll l.val (Rust.bytes b.val))
    have := hf.length
    simp only [Rust.bytes_length] at this
    scalar_tac
end Refine.Helped.Bits
