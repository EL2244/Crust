import Refine.MoulinBlock.Proof.Engine.Params
import Refine.MoulinUnaided.Proof.Engine.Bridge
/-! # src/engine/multiply.rs: the top bits of a residue, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.long.multiply
theorem q_val : (Q : ℤ) = 23384025720520326145284231844345497958018837578241 := by norm_num
/-- The estimate is the rounded quotient or one less, and the sign of the rest tells which. -/
theorem estimate {x B D e : ℤ} (hx : 0 ≤ x ∧ x < 23384025720520326145284231844345497958018837578241) (hB : 0 < B ∧ B ≤ 2 ^ 56) (hD : 2 * D * B = 2 ^ 125) (D0 : 0 < D)
    (he : e = (x / 2 ^ 102 * 9223372224909011800 + D) / (2 * D)) :
    let r := x * (2 * B) - 23384025720520326145284231844345497958018837578241 * (2 * e + 1)
    0 ≤ e ∧ e ≤ 2 ^ 57 ∧ |r| < 2 ^ 170 ∧ rnd (B * x) 23384025720520326145284231844345497958018837578241 = if r < 0 then e else e + 1 := by
  intro r
  have t0 : 0 ≤ x / 2 ^ 102 := by omega
  have h1 : e * (2 * D) ≤ x / 2 ^ 102 * 9223372224909011800 + D := he ▸ Int.ediv_mul_le _ (by omega)
  have h2 : x / 2 ^ 102 * 9223372224909011800 + D < (e + 1) * (2 * D) := he ▸ Int.lt_ediv_add_one_mul_self _ (by omega)
  have e0 : 0 ≤ e := he ▸ Int.ediv_nonneg (by omega) (by omega)
  have s : x = 2 ^ 102 * (x / 2 ^ 102) + x % 2 ^ 102 := by omega
  have m : 0 ≤ x % 2 ^ 102 ∧ x % 2 ^ 102 < 2 ^ 102 ∧ x / 2 ^ 102 < 2 ^ 62 := by omega
  generalize x / 2 ^ 102 = t, x % 2 ^ 102 = u at *
  have k1 := mul_le_mul_of_nonneg_right h1 hB.1.le
  have k2 := mul_lt_mul_of_pos_right h2 hB.1
  have a1 : e * (2 * D) * B = e * 2 ^ 125 := by rw [mul_assoc, hD]
  have a2 : (e + 1) * (2 * D) * B = (e + 1) * 2 ^ 125 := by rw [mul_assoc, hD]
  have b1 : 0 ≤ t * B := mul_nonneg t0 hB.1.le
  have b2 : t * B ≤ 2 ^ 62 * 2 ^ 56 := mul_le_mul m.2.2.le hB.2 hB.1.le (by norm_num)
  have c1 : 0 ≤ u * B := mul_nonneg m.1 hB.1.le
  have c2 : u * B ≤ 2 ^ 102 * 2 ^ 56 := mul_le_mul m.2.1.le hB.2 hB.1.le (by norm_num)
  have hr : r = 2 * (2 ^ 102 * (t * B) + u * B) - 23384025720520326145284231844345497958018837578241 * (2 * e + 1) := by simp only [r, s]; ring
  have hy : B * x = 2 ^ 102 * (t * B) + u * B := by rw [s]; ring
  have d1 : (t * 9223372224909011800 + D) * B = 9223372224909011800 * (t * B) + 2 ^ 124 := by linarith
  rw [a1, d1] at k1; rw [a2, d1] at k2
  rw [rnd, hy]
  clear_value r
  generalize t * B = T, u * B = U at *
  have lo : -(2 * 23384025720520326145284231844345497958018837578241) ≤ r := by linarith
  have hi : r < 2 * 23384025720520326145284231844345497958018837578241 := by linarith
  refine ⟨e0, by linarith, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
  rw [show 2 * (2 ^ 102 * T + U) + 23384025720520326145284231844345497958018837578241 = r + 2 * 23384025720520326145284231844345497958018837578241 * (e + 1) by linarith]
  clear * - lo hi
  split <;> omega
theorem modulus_q : top_bits.MODULUS ⦃ r => big r = 23384025720520326145284231844345497958018837578241 ⦄ := by
  unfold top_bits.MODULUS
  exact spec_mono (value_spec (m := .Q1)) fun _ h => by rw [h, value_eq.1, q_val]
theorem low_bits : top_bits.LOW ⦃ r => r.val = 102 ⦄ := by
  unfold top_bits.LOW
  refine spec_bind modulus_q fun m hm => spec_bind (bits_spec _ (by rw [hm]; norm_num)) fun b hb => ?_
  rw [hm, size_eq (k := 163) (by decide) (by decide)] at hb
  step*
theorem factor_spec : top_bits.FACTOR ⦃ r => r.val = 9223372224909011800 ⦄ := by
  unfold top_bits.FACTOR
  step as ⟨a, ha, _⟩
  have ea : a.val = 2 ^ 125 := by rw [ha]; simp [I128.size, I128.numBits]; decide
  refine spec_bind modulus_q fun m hm => spec_bind low_bits fun l hl => spec_bind (shr_spec _ l (by omega)) fun s hs => ?_
  refine spec_bind (low_i128_spec _) fun w hw => ?_
  have ew : w.val = 4611685924400271824 := by rw [hw, hs, hm, hl]; decide
  clear * - ea ew
  step as ⟨v, hv⟩
  step as ⟨z, hz⟩
  rw [IScalar.hcast_val_eq, hz, ea, hv, ew]; decide
variable [X : Ext]
theorem form_multiply (n : Usize) (h : 0 < n.val ∧ n.val ≤ 128) :
    engine.long.multiply.form n ⦃ v => formOf v = ⟨16384, bt n, 2 ^ bt n⟩ ⦄ := by
  unfold engine.long.multiply.form
  refine spec_bind (product_bits_spec n h) fun b hb => ?_
  step as ⟨m, hm, _⟩
  have : (2 : ℕ) ^ bt n ≤ 2 ^ 51 := Nat.pow_le_pow_right (by omega) hb.2.2
  have e : m.val = 2 ^ bt n := by
    rw [hm, hb.1, Nat.shiftLeft_eq]; simp only [U64.size, U64.numBits, UScalarTy.numBits]; simp; omega
  simp only [formOf, hb.1, e]; simp [ring.N]
theorem top_bits_spec (x) (hx : 0 ≤ big x ∧ big x < Q) (b : U32) (hb : 1 ≤ b.val ∧ b.val ≤ 56) :
    top_bits x b ⦃ r => (r.val : ℤ) = rnd (2 ^ b.val * big x) Q % 2 ^ b.val ⦄ := by
  rw [q_val] at hx ⊢
  have pB : (2 : ℕ) ^ b.val ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) hb.2
  have pD : (2 : ℕ) ^ (124 - b.val) ≤ 2 ^ 123 := Nat.pow_le_pow_right (by omega) (by omega)
  have est := fun e => estimate (e := e) (B := 2 ^ b.val) (D := 2 ^ (124 - b.val)) hx ⟨by positivity, by exact_mod_cast pB⟩
    (by rw [mul_assoc, ← pow_add, show 124 - b.val + b.val = 124 by omega]; norm_num) (by positivity)
  unfold top_bits
  refine spec_bind low_bits fun l hl => spec_bind (shr_spec _ l (by omega)) fun s hs => ?_
  step as ⟨t, ht⟩
  have et : (t.val : ℤ) = big x / 2 ^ 102 := by
    have := big_word s
    rw [show s.val[0]! = t from get_of ht, hs, hl] at this
    clear * - this hx
    omega
  have t62 : t.val < 2 ^ 62 := by clear * - et hx; omega
  clear ht hs hl
  replace et := fun (_ : Unit) => et
  clear hx
  refine spec_bind factor_spec fun f hf => spec_bind (wide_spec t f) fun w hw => ?_
  step as ⟨i5, a5⟩
  step as ⟨i6, a6, _⟩
  have e6 : i6.val = 2 ^ (124 - b.val) := by
    rw [a6, a5, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; simp; clear * - pD; omega
  step as ⟨i7, a7⟩
  have e7 : i7.val = t.val * 9223372224909011800 + 2 ^ (124 - b.val) := by
    rw [a7, core.num.U128.wrapping_add_val_eq, hw, hf, e6]
    exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; clear * - pD t62; omega)
  step as ⟨i8, a8⟩
  step as ⟨i9, a9, _⟩
  have e9 : (i9.val : ℤ) = (big x / 2 ^ 102 * 9223372224909011800 + 2 ^ (124 - b.val)) / (2 * 2 ^ (124 - b.val)) := by
    rw [a9, Nat.shiftRight_eq_div_pow, e7, a8, show 125 - b.val = 124 - b.val + 1 by omega, pow_succ', ← et ()]; push_cast; rfl
  obtain ⟨-, e1, e2, e3⟩ := est _ e9
  have n9 : i9.val ≤ 2 ^ 57 := by exact_mod_cast e1
  clear * - hb n9 e2 e3 pB
  replace e2 := fun (_ : Unit) => e2
  replace e3 := fun (_ : Unit) => e3
  step as ⟨e, he⟩
  have ee : e.val = i9.val := he ▸ cast_down (by omega)
  step as ⟨i10, a10⟩
  refine spec_bind (shl_spec _ i10 (by omega)) fun y hy => ?_
  step as ⟨i12, a12, _⟩
  have e12 : i12.val = e.val * 2 ^ 1 := by
    rw [a12, Nat.shiftLeft_eq]; simp only [U64.size, U64.numBits, UScalarTy.numBits]; simp; omega
  step as ⟨i13, a13, _⟩
  have e13 : i13.val = e.val * 2 ^ 1 + 1 := by rw [a13, UScalar.val_or, e12]; exact or_add (by norm_num)
  refine spec_bind modulus_q fun m hm => spec_bind (mul_u64_spec _ i13) fun p hp => spec_bind (big_sub _ _) fun r hr => ?_
  have er : big r = big x * (2 * 2 ^ b.val) - 23384025720520326145284231844345497958018837578241 * (2 * i9.val + 1) := by
    obtain ⟨u, hu⟩ := wrap_mod (big x * 2 ^ i10.val)
    obtain ⟨v, hv⟩ := wrap_mod (big m * i13.val)
    rw [hr, ← wrap_eq ((e2 ()).trans (by norm_num)), hy, hp, hu, hv, hm, a10, e13, ee, pow_succ']
    refine wrap_congr (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd ⟨u - v, ?_⟩))
    push_cast; ring
  replace er := fun (_ : Unit) => er
  clear hr hp hm hy
  step as ⟨i16, a16⟩
  refine spec_bind (sign_spec _) fun g hg => ?_
  simp only [core.hint.black_box, bind_tc_ok]
  step as ⟨i19, a19⟩
  step as ⟨i20, a20, _⟩
  have e20 : i20.val = 2 ^ b.val := by
    rw [a20, Nat.shiftLeft_eq]; simp only [U64.size, U64.numBits, UScalarTy.numBits]; simp; omega
  have : 0 < 2 ^ b.val := by positivity
  step as ⟨i21, a21⟩
  have e19 : (i19.val : ℤ) = rnd (2 ^ b.val * big x) 23384025720520326145284231844345497958018837578241 := by
    rw [e3 (), ← er (), a19, a16, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_add_val_eq, ee]
    simp only [UScalar.size, UScalarTy.numBits]
    split
    · rw [hg.1 ‹_›, show (1#u64 : U64).val = 1 from rfl]; clear * - n9; omega
    · rw [hg.2 ‹_›, show (1#u64 : U64).val = 1 from rfl]; clear * - n9; omega
  rw [UScalar.val_and, a21, e20, Nat.and_two_pow_sub_one_eq_mod, ← e19]; push_cast; rfl
end Refine.MoulinBlock.Engine
