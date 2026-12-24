import Refine.SeedEngine.Proof.K.Basic
import Rust.SeedEngine.Funs.Small
/-! # Products and inverses in E -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine
variable {m : ℕ} {x y : K}

@[step] theorem of_spec (n : Usize) : small.Small.of n ⦃ e => IsSmall e (degree n.val) ⦄ := by
  unfold small.Small.of degree
  split
  · rw [if_pos (by scalar_tac)]; simp [IsSmall, Degree, lowTerms]
  · rw [if_neg (show ¬ n.val < 4 by scalar_tac)]
    split
    · rw [if_pos (by scalar_tac)]; simp [IsSmall, Degree, lowTerms]
    · rw [if_neg (by scalar_tac)]; simp [IsSmall, Degree, lowTerms]
theorem _root_.Refine.SeedEngine.Degree.bounds (h : Degree m) : 2 ≤ m ∧ m ≤ 8 ∧ lowTerms m < 2 ^ m := by
  rcases h with rfl | rfl | rfl <;> simp [lowTerms]
theorem _root_.Refine.SeedEngine.IsE.xor {a b : U8} (ha : IsE m a x) (hb : IsE m b y) : IsE m (a ^^^ b) (x + y) :=
  ⟨by rw [UScalar.val_xor]; exact Nat.xor_lt_two_pow ha.1 hb.1, by rw [UScalar.val_xor, inE, digits_xor, ← ha.2, ← hb.2]; rfl⟩
theorem isE_zero : IsE m 0#u8 0 := ⟨Nat.two_pow_pos m, digits_zero _⟩
theorem isE_one (h : Degree m) : IsE m 1#u8 1 := ⟨Nat.one_lt_two_pow (by have := h.bounds; omega), digits_one _⟩
/-- The product with z is a shift, and the bit that leaves comes back as the low terms. -/
theorem inE_double (h : Degree m) {a : ℕ} (ha : a < 2 ^ m) :
    zeta m * inE m a = inE m (a * 2 % 2 ^ m) + ((a.testBit (m - 1)).toNat : K) * inE m (lowTerms m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := h.bounds; omega⟩
  have e : a * 2 / 2 ^ (n + 1) = (a.testBit n).toNat := by
    rw [pow_succ, Nat.mul_div_mul_right _ _ two_pos, div_two_pow, Nat.div_eq_of_lt ha]; simp
  have := digits_shift (zeta (n + 1)) a 1
  rw [pow_one, pow_one, ← Nat.mod_add_div (a * 2) (2 ^ (n + 1)), digits_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)), e,
    zeta_root h] at this
  rw [inE, mul_comm, ← this, Nat.add_sub_cancel]
  cases a.testBit n <;> simp [inE]
@[step] theorem double_spec (e : small.Small) (a : U8) (h : IsSmall e m) (ha : IsE m a x) :
    small.Small.double e a ⦃ r => IsE m r (zeta m * x) ⦄ := by
  unfold small.Small.double
  obtain ⟨hd, hm, hl⟩ := h
  obtain ⟨h2, h8, hlow⟩ := hd.bounds
  have hp : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) h8
  have hp' := Nat.two_pow_pos m
  have := ha.1
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have h2' : i2.val = 2 ^ m := by
    rw [h2, hm, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega)
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨s, hs⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  have e1 : i1.val = a.val * 2 := by
    rw [h1, hi, U8.cast_U32_val_eq, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega)
  have e4 : i4.val = a.val * 2 % 2 ^ m := by rw [h4, UScalar.val_and, e1, h3, h2', Nat.and_two_pow_sub_one_eq_mod]
  have lt := Nat.mod_lt (a.val * 2) hp'
  have es : s.val = a.val * 2 % 2 ^ m := by
    rw [hs, UScalar.cast_val_eq, e4]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  have hb : i7 = 1#u8 ↔ a.val.testBit (m - 1) := by
    rw [UScalar.eq_equiv, h7, UScalar.val_and, h6, h5, hm, show (1#u8 : U8).val = 1 from rfl, shr_and_one]
  have hs' : IsE m s (inE m (a.val * 2 % 2 ^ m)) := ⟨es ▸ lt, by rw [es]⟩
  rw [← ha.2, inE_double hd ha.1]
  split
  · rw [hb.1 ‹_›, spec_ok]
    simpa using hs'.xor (b := e.low) ⟨hl ▸ hlow, by rw [hl]⟩
  · have : a.val.testBit (m - 1) = false := by simpa [hb] using ‹¬ i7 = 1#u8›
    rw [this, spec_ok]; simpa using hs'
@[step] theorem mulE_spec (e : small.Small) (a b : U8) (h : IsSmall e m) (ha : IsE m a x) (hb : IsE m b y) :
    small.Small.mul e a b ⦃ r => IsE m r (x * y) ⦄ := by
  unfold small.Small.mul small.Small.mul_loop
  have h8 := h.1.bounds.2.1
  have hm := h.2.1
  refine index_loop _ (fun c (s : U8 × U8) => IsE m s.1 (x * ∑ i ∈ Finset.range c, ((b.val.testBit i).toNat : K) * zeta m ^ i) ∧
    IsE m s.2 (zeta m ^ c * x)) _ _ _ _ (by simp) ⟨by simpa using isE_zero, by simpa using ha⟩ ?_ ?_
  · rintro c it it' ⟨out, p⟩ hc n ⟨h1, h2⟩
    simp only [small.Small.mul_loop.body, n, bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have hb : i3 = 1#u8 ↔ b.val.testBit c.val := by
      rw [UScalar.eq_equiv, e3, UScalar.val_and, e2, show (1#u8 : U8).val = 1 from rfl, shr_and_one]
    have key : (if i3 = 1#u8 then ok (out ^^^ p) else ok out : Result U8) ⦃ r =>
        IsE m r (x * ∑ i ∈ Finset.range (c.val + 1), ((b.val.testBit i).toNat : K) * zeta m ^ i) ⦄ := by
      rw [Finset.sum_range_succ, mul_add]
      split
      · rw [hb.1 ‹_›, spec_ok]; convert h1.xor h2 using 2; simp [mul_comm]
      · have : b.val.testBit c.val = false := by simpa [hb] using ‹¬ i3 = 1#u8›
        rw [this, spec_ok]; simpa using h1
    refine spec_bind key fun o ho => spec_bind (double_spec e p h h2) fun q hq => (spec_ok _).2 ⟨_, rfl, ho, ?_⟩
    exact (by ring : zeta m * (zeta m ^ c.val * x) = zeta m ^ (c.val + 1) * x) ▸ hq
  · rintro it it' ⟨out, p⟩ n ⟨h1, -⟩
    simp only [small.Small.mul_loop.body, n, bind_tc_ok]
    rw [hm, ← digits_eq _ hb.1] at h1
    exact (spec_ok _).2 ⟨_, rfl, hb.2 ▸ h1⟩
@[step] theorem inverseE_spec (e : small.Small) (a : U8) (h : IsSmall e m) (ha : IsE m a x) :
    small.Small.inverse e a ⦃ r => IsE m r (Ring.inverse x) ⦄ := by
  unfold small.Small.inverse small.Small.inverse_loop
  have h2 := h.1.bounds.1
  have hm := h.2.1
  refine index_loop _ (fun c (s : U8 × U8) => ∃ p n, 2 ^ c = p * 2 ∧ n + 2 = p * 2 ∧ IsE m s.1 (x ^ n) ∧ IsE m s.2 (x ^ p))
    _ _ _ _ (by simp; omega) ⟨1, 0, rfl, rfl, by simpa using isE_one h.1, by simpa using ha⟩ ?_ ?_
  · rintro c it it' ⟨out, s⟩ hc n ⟨p, k, e1, e2, h1, h2⟩
    simp only [small.Small.inverse_loop.body, n, bind_tc_ok]
    refine spec_bind (mulE_spec e s s h h2 h2) fun t ht => spec_bind (mulE_spec e out t h h1 ht) fun o ho =>
      (spec_ok _).2 ⟨_, rfl, p * 2, k + p * 2, by rw [← e1, pow_succ 2], by omega, ?_, ?_⟩
    · exact (by ring : x ^ k * (x ^ p * x ^ p) = x ^ (k + p * 2)) ▸ ho
    · exact (by ring : x ^ p * x ^ p = x ^ (p * 2)) ▸ ht
  · rintro it it' ⟨out, s⟩ n ⟨p, k, e1, e2, h1, -⟩
    simp only [small.Small.inverse_loop.body, n, bind_tc_ok]
    rw [hm] at e1
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h2
    rw [inverse_eq_pow isField_K (n := k) (by omega) (by rw [e2, ← e1, ← ha.2]; exact pow_card_E h.1 ha.1)]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩

end Refine.SeedEngine.Proof
