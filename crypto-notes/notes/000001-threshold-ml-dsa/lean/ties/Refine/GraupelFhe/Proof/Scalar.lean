import Refine.GraupelFhe.Proof.Base
/-! # Arithmetic on single words -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

theorem sz8 : UScalar.size .U8 = 256 := by simp [U8.size_eq]
theorem sz32 : UScalar.size .U32 = 4294967296 := by simp [U32.size_eq]
theorem sz64 : UScalar.size .U64 = 18446744073709551616 := by simp [U64.size_eq]
theorem sz128 : UScalar.size .U128 = 340282366920938463463374607431768211456 := by simp [U128.size_eq]
theorem lt32 (x : U32) : x.val < 4294967296 := by scalar_tac
theorem lt64 (x : U64) : x.val < 18446744073709551616 := by scalar_tac
theorem up64 (x : U32) : (UScalar.cast .U64 x).val = x.val := by simp
theorem up128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by simp
theorem down32 {ty : UScalarTy} (x : UScalar ty) : (UScalar.cast .U32 x).val = x.val % 4294967296 := by
  rw [UScalar.cast_val_eq]; rfl
theorem down64 {ty : UScalarTy} (x : UScalar ty) : (UScalar.cast .U64 x).val = x.val % 18446744073709551616 := by
  rw [UScalar.cast_val_eq]; rfl
theorem min32 (a b : U32) : (core.cmp.impls.OrdU32.min a b).val = min a.val b.val := by simp
theorem mod_two {a m : ℕ} (h : a < 2 * m) : a % m = if a < m then a else a - m := by
  split_ifs with c
  · exact Nat.mod_eq_of_lt c
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

@[step] theorem reduce_spec (a m : U32) (hm : m.val ≤ 2 ^ 31) (h : a.val < 2 * m.val) :
    kernel.portable.reduce a m ⦃ r => r.val = a.val % m.val ⦄ := by
  unfold kernel.portable.reduce
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have := lt32 a
  rw [hj, min32, hi, core.num.U32.wrapping_sub_val_eq, sz32, mod_two h]
  split_ifs <;> omega
@[step] theorem fold_spec (a : U64) (r : U32) (hr : r.val < 2 ^ 30) :
    kernel.portable.fold a r ⦃ x => x.val = a.val % 2 ^ 32 + a.val / 2 ^ 32 * r.val ⦄ := by
  unfold kernel.portable.fold
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have ha := lt64 a
  rw [Nat.shiftRight_eq_div_pow] at hi
  have hl : (a &&& 4294967295#u64).val = a.val % 2 ^ 32 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod a.val 32
  have hm : i.val * r.val ≤ 2 ^ 32 * 2 ^ 30 := Nat.mul_le_mul (by omega) hr.le
  rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, up64, hl, sz64, ← hi]
  omega
@[step] theorem factor_spec (w p : U64) (hp : p.val < 2 ^ 32) (h : w.val < p.val) :
    kernel.portable.factor w p ⦃ r => r.1.val = w.val ∧ r.2.val = w.val * 2 ^ 32 / p.val ⦄ := by
  unfold kernel.portable.factor
  simp only [lift, bind_tc_ok]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have e : i1.val = w.val * 2 ^ 32 := by
    rw [h1, Nat.shiftLeft_eq, U64.size_eq]; exact Nat.mod_eq_of_lt (by omega)
  have b : w.val * 2 ^ 32 / p.val < 2 ^ 32 := Nat.div_lt_of_lt_mul (by nlinarith)
  rw [down32, down32, h2, e]
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt b⟩
theorem shoup_bound {a w p : ℕ} (ha : a < 2 ^ 32) (hw : w < p) :
    a * (w * 2 ^ 32 / p) / 2 ^ 32 * p ≤ a * w ∧ a * w < a * (w * 2 ^ 32 / p) / 2 ^ 32 * p + 2 * p := by
  have hp : 0 < p := by omega
  have h1 := Nat.div_add_mod (w * 2 ^ 32) p
  have h2 := Nat.mod_lt (w * 2 ^ 32) hp
  generalize w * 2 ^ 32 / p = t at *
  generalize w * 2 ^ 32 % p = s at *
  have h3 := Nat.div_add_mod (a * t) (2 ^ 32)
  have h4 := Nat.mod_lt (a * t) (show 0 < 2 ^ 32 by norm_num)
  generalize a * t / 2 ^ 32 = q at *
  generalize a * t % 2 ^ 32 = e at *
  have k : 2 ^ 32 * (a * w) = 2 ^ 32 * (q * p) + (e * p + a * s) := by
    calc 2 ^ 32 * (a * w) = a * (w * 2 ^ 32) := by ring
      _ = (a * t) * p + a * s := by rw [← h1]; ring
      _ = _ := by rw [← h3]; ring
  have k1 : e * p ≤ 2 ^ 32 * p := Nat.mul_le_mul_right _ h4.le
  have k2 : a * s < 2 ^ 32 * p := Nat.mul_lt_mul'' ha h2
  constructor <;> omega
@[step] theorem shoup_spec (a : U32) (w : U32 × U32) (p : U32) (hp : p.val < 2 ^ 30) (hw : w.1.val < p.val)
    (hw' : w.2.val = w.1.val * 2 ^ 32 / p.val) : kernel.portable.shoup a w p ⦃ r => r.val = a.val * w.1.val % p.val ⦄ := by
  obtain ⟨w1, w2⟩ := w
  unfold kernel.portable.shoup
  simp only [lift, bind_tc_ok] at *
  have ha := lt32 a
  have h2 := lt32 w2
  have hm : a.val * w2.val < 4294967296 * 4294967296 := Nat.mul_lt_mul'' ha h2
  have : (UScalar.cast .U64 a).val * (UScalar.cast .U64 w2).val ≤ U64.max := by rw [up64, up64, U64.max_eq]; omega
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  rw [up64, up64] at h4
  rw [Nat.shiftRight_eq_div_pow, h4] at h5
  obtain ⟨lo, hi⟩ := shoup_bound ha hw
  rw [← hw', ← h5] at lo hi
  have hq : (UScalar.cast .U32 i5).val = i5.val := by rw [down32]; omega
  have e : (core.num.U32.wrapping_sub (core.num.U32.wrapping_mul a w1)
      (core.num.U32.wrapping_mul (UScalar.cast .U32 i5) p)).val = a.val * w1.val - i5.val * p.val := by
    rw [core.num.U32.wrapping_sub_val_eq, core.num.U32.wrapping_mul_val_eq, core.num.U32.wrapping_mul_val_eq, hq, sz32]
    omega
  step as ⟨r, hr⟩
  rw [hr, e]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le lo
  rw [hd, Nat.add_sub_cancel_left, Nat.mul_add_mod_self_right]
@[step] theorem montgomery_spec (x : U64) (p inverse : U32) (hp : p.val < 2 ^ 30) (hi : inverse.val * p.val % 2 ^ 32 = 1)
    (hx : x.val < 2 ^ 33 * p.val) :
    kernel.portable.montgomery x p inverse ⦃ r => r.val < p.val ∧ r.val * 2 ^ 32 % p.val = x.val % p.val ⦄ := by
  unfold kernel.portable.montgomery
  simp only [lift, bind_tc_ok]
  have hp0 : 0 < p.val := by
    rcases Nat.eq_zero_or_pos p.val with h | h
    · rw [h] at hx; omega
    · exact h
  generalize hm : core.num.U32.wrapping_mul (UScalar.cast .U32 x) inverse = m
  have vm : m.val = x.val % 4294967296 * inverse.val % 4294967296 := by
    rw [← hm, core.num.U32.wrapping_mul_val_eq, down32, sz32]
  have bm := lt32 m
  have hmp : m.val * p.val < 4294967296 * p.val := Nat.mul_lt_mul_of_pos_right bm hp0
  have : (UScalar.cast .U64 m).val * (UScalar.cast .U64 p).val ≤ U64.max := by rw [up64, up64, U64.max_eq]; omega
  step as ⟨i4, h4⟩
  step as ⟨high, hh⟩
  step as ⟨i5, h5⟩
  rw [up64, up64] at h4
  rw [Nat.shiftRight_eq_div_pow, h4] at hh
  rw [Nat.shiftRight_eq_div_pow] at h5
  have low : m.val * p.val % 4294967296 = x.val % 4294967296 := by
    rw [vm, Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, show inverse.val * p.val % 4294967296 = 1 from hi, mul_one, Nat.mod_mod, Nat.mod_mod]
  have e : (core.num.U32.wrapping_add (core.num.U32.wrapping_sub (UScalar.cast .U32 i5) (UScalar.cast .U32 high)) p).val =
      i5.val + p.val - high.val := by
    rw [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_sub_val_eq, down32, down32, sz32]
    omega
  generalize core.num.U32.wrapping_add _ p = i9 at e ⊢
  step as ⟨i10, h10⟩
  have : i10.val ≤ 2 ^ 31 := by omega
  have : i9.val < 2 * i10.val := by omega
  step as ⟨i11, h11⟩
  have b11 : i11.val < 2 * p.val := by rw [h11, h10]; exact Nat.mod_lt _ (by omega)
  step as ⟨r, hr⟩
  refine ⟨hr ▸ Nat.mod_lt _ hp0, ?_⟩
  rw [hr, h11, h10, Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl), Nat.mod_mul_mod, e]
  have k : (i5.val + p.val - high.val) * 2 ^ 32 + m.val * p.val = x.val + 2 ^ 32 * p.val := by omega
  rw [← Nat.add_mul_mod_self_right _ m.val, k, Nat.add_mul_mod_self_right]
@[step] theorem mulm_spec (a b p : U64) (hp : 0 < p.val) : kernel.mulm a b p ⦃ r => r.val = a.val * b.val % p.val ⦄ := by
  unfold kernel.mulm
  simp only [lift, bind_tc_ok]
  have h := U64.checked_mul_bv_spec a b
  split
  · have ha := lt64 a
    have hb := lt64 b
    have hm : a.val * b.val < 18446744073709551616 * 18446744073709551616 := Nat.mul_lt_mul'' ha hb
    have : (UScalar.cast .U128 a).val * (UScalar.cast .U128 b).val ≤ U128.max := by rw [up128, up128, U128.max_eq]; omega
    step as ⟨i2, h2⟩
    have : (UScalar.cast .U128 p).val ≠ 0 := by rw [up128]; omega
    step as ⟨i4, h4⟩
    rw [up128, h2, up128, up128] at h4
    have := Nat.mod_lt (a.val * b.val) hp
    have := lt64 p
    rw [down64]; omega
  · rename_i x hx
    rw [hx] at h
    step as ⟨r, hr⟩
    rw [hr, h.2.1]
@[step] theorem powm_spec (a e p : U64) (hp : 1 < p.val) : kernel.powm a e p ⦃ r => r.val = a.val ^ e.val % p.val ⦄ := by
  unfold kernel.powm
  step as ⟨a1, h1⟩
  unfold kernel.powm_loop
  apply loop.spec_decr_nat (fun x => x.2.1.val) (fun x => x.2.2.val < p.val ∧
    x.2.2.val * x.1.val ^ x.2.1.val % p.val = a.val ^ e.val % p.val)
  · rintro ⟨b, f, w⟩ ⟨h0, h⟩
    simp only at h0 h ⊢
    unfold kernel.powm_loop.body
    by_cases c : f > 0#u64
    · rw [if_pos c]
      simp only [lift, bind_tc_ok]
      have c' : 0 < f.val := by scalar_tac
      have odd : (f &&& 1#u64).val = f.val % 2 := by simp [Nat.and_one_is_mod]
      have pw : b.val ^ f.val = b.val ^ (f.val % 2) * (b.val * b.val) ^ (f.val / 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add, Nat.mod_add_div]
      have key : (if (f &&& 1#u64) = 1#u64 then kernel.mulm w b p else Result.ok w) ⦃ w' =>
          w'.val = w.val * b.val ^ (f.val % 2) % p.val ⦄ := by
        split_ifs with d
        · step as ⟨w1, hw⟩
          have : f.val % 2 = 1 := by rw [← odd, d]; rfl
          rw [hw, this, pow_one]
        · have : f.val % 2 = 0 := by
            have : (f &&& 1#u64).val ≠ 1 := fun q => d (UScalar.eq_of_val_eq q)
            omega
          rw [spec_ok, this, pow_zero, mul_one, Nat.mod_eq_of_lt h0]
      obtain ⟨w', ew, hw⟩ := spec_imp_exists key
      rw [ew, bind_tc_ok]
      step as ⟨b1, hb⟩
      step as ⟨f1, hf⟩
      rw [Nat.shiftRight_eq_div_pow] at hf
      refine ⟨hw ▸ Nat.mod_lt _ (by omega), ?_, by omega⟩
      rw [← h, pw, hw, hb, hf, Nat.mod_mul_mod, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, mul_assoc]
    · have : f.val = 0 := by scalar_tac
      rw [if_neg c]
      simp only [spec_ok]
      rw [← h, this, pow_zero, mul_one, Nat.mod_eq_of_lt h0]
  · refine ⟨hp, ?_⟩
    show 1 * a1.val ^ e.val % p.val = _
    rw [one_mul, h1, ← Nat.pow_mod]
@[step] theorem invm_spec (a p : U64) (hp : p.val.Prime) (h2 : 2 < p.val) :
    kernel.invm a p ⦃ r => r.val = ((a.val : ZMod p.val)⁻¹).val ⦄ := by
  unfold kernel.invm
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  have := Fact.mk hp
  rw [hr, ← ZMod.val_natCast, Nat.cast_pow, hi]
  congr 1
  by_cases h : (a.val : ZMod p.val) = 0
  · rw [h, inv_zero, zero_pow (by omega)]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show p.val - 2 + 1 = p.val - 1 by omega, ZMod.pow_card_sub_one_eq_one h]
@[step] theorem inverse_word_spec (p : U32) (hp : p.val % 2 = 1) : kernel.inverse_word p ⦃ r => r.val * p.val % 2 ^ 32 = 1 ⦄ := by
  unfold kernel.inverse_word kernel.inverse_word_loop
  have cast (a : ℕ) : ((a % UScalar.size .U32 : ℕ) : ZMod (2 ^ 32)) = a := by rw [sz32]; exact ZMod.natCast_mod a (2 ^ 32)
  refine Rust.index_loop _ (fun k (x : U32) => 1 - (p.val * x.val : ZMod (2 ^ 32)) = (1 - (p.val * p.val : ZMod (2 ^ 32))) ^ 2 ^ k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    simp only [kernel.inverse_word_loop.body, e, bind_tc_ok, lift, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have l := Nat.mod_lt (p.val * x.val) (show 0 < 4294967296 by norm_num)
    rw [pow_succ 2 i.val, pow_mul, ← h, core.num.U32.wrapping_mul_val_eq, cast, core.num.U32.wrapping_sub_val_eq, Nat.cast_mul, cast,
      core.num.U32.wrapping_mul_val_eq, Nat.cast_add, Nat.cast_sub (by rw [sz32]; exact l.le), cast, sz32,
      show ((4294967296 : ℕ) : ZMod (2 ^ 32)) = 0 from ZMod.natCast_self (2 ^ 32)]
    simp only [UScalar.ofNatCore_val_eq]
    push_cast
    ring
  · intro it it' x e h
    simp only [kernel.inverse_word_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    obtain ⟨n, hn⟩ : ∃ n, p.val * p.val = 8 * n + 1 := by
      refine ⟨p.val * p.val / 8, ?_⟩
      have : p.val * p.val % 8 = 1 := by
        have : p.val % 8 = 1 ∨ p.val % 8 = 3 ∨ p.val % 8 = 5 ∨ p.val % 8 = 7 := by omega
        rcases this with h | h | h | h <;> rw [Nat.mul_mod, h]
      omega
    have z : (1 - (p.val * p.val : ZMod (2 ^ 32))) ^ 2 ^ 5 = 0 := by
      rw [← Nat.cast_mul, hn]
      push_cast
      have : (8 : ZMod (2 ^ 32)) ^ 32 = 0 := by decide +kernel
      calc (1 - (8 * (n : ZMod (2 ^ 32)) + 1)) ^ 32 = 8 ^ 32 * n ^ 32 := by ring
        _ = 0 := by rw [this, zero_mul]
    have h' : ((x.val * p.val : ℕ) : ZMod (2 ^ 32)) = (1 : ℕ) := by
      have : (5#usize).val = 5 := rfl
      rw [this, z] at h
      push_cast
      linear_combination -h
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h'
@[step] theorem power_of_generator_spec (r e : Usize) (hr : 1 < r.val) :
    kernel.power_of_generator r e ⦃ x => x.val = generator r.val ^ e.val % r.val ⦄ := by
  unfold kernel.power_of_generator
  have key : (if r = 7#usize then Result.ok 3#u64 else Result.ok 2#u64) ⦃ g => g.val = generator r.val ⦄ := by
    unfold generator
    split_ifs with c d d
    · simp
    · exact absurd (congrArg UScalar.val c) d
    · exact absurd (UScalar.eq_of_val_eq d) c
    · simp
  obtain ⟨g, eg, hg⟩ := spec_imp_exists key
  rw [eg]
  simp only [lift, bind_tc_ok]
  have h1 := Rust.usize_cast_u64 r
  have h2 := Rust.usize_cast_u64 e
  have : 1 < (UScalar.cast .U64 r).val := by omega
  step as ⟨x, hx⟩
  rw [h1, h2, hg] at hx
  have := Nat.mod_lt (generator r.val ^ e.val) (show 0 < r.val by omega)
  rw [UScalar.cast_val_eq, ← hx]
  exact Nat.mod_eq_of_lt (lt_trans (by omega) (UScalar.hBounds r))
theorem reverse_val (x : U8) : (⟨x.bv.reverse⟩ : U8).val = Fips204.Ntt.brv x.val := by
  rw [← reverse8_eq _ (by scalar_tac), reverse8]
  show x.bv.reverse.toNat = (BitVec.ofNat 8 x.bv.toNat).reverse.toNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem brv_lt : ∀ m < 256, Fips204.Ntt.brv m < 256 := by decide +kernel
@[step] theorem exponent_spec (i : Usize) : kernel.exponent i ⦃ x => x.val = 2 * Fips204.Ntt.brv (i.val % 256) + 1 ⦄ := by
  unfold kernel.exponent
  simp only [lift, bind_tc_ok, core.num.U8.reverse_bits]
  have h := reverse_val (UScalar.cast .U8 i)
  generalize (⟨(UScalar.cast .U8 i).bv.reverse⟩ : U8) = y at h ⊢
  rw [UScalar.cast_val_eq] at h
  have hy : (UScalar.cast .Usize y).val = y.val := by simp
  have : y.val < 256 := by scalar_tac
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [hb, ha, hy, h]; rfl
@[step] theorem entry_spec (e : Usize) : kernel.entry e ⦃ x => x.val = Fips204.Ntt.brv (e.val % 512 / 2) ⦄ := by
  unfold kernel.entry
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  simp only [lift, bind_tc_ok, core.num.U8.reverse_bits, spec_ok]
  have h := reverse_val (UScalar.cast .U8 b)
  generalize (⟨(UScalar.cast .U8 b).bv.reverse⟩ : U8) = y at h ⊢
  have hy : (UScalar.cast .Usize y).val = y.val := by simp
  rw [hy, h, UScalar.cast_val_eq, Nat.mod_eq_of_lt (show b.val < 2 ^ UScalarTy.U8.numBits from (by omega : b.val < 256)), hb, ha]
theorem barrett_bound {y p : ℕ} (hy : y < 2 ^ 64) (hp : 0 < p) :
    y * ((2 ^ 64 - 1) / p) / 2 ^ 64 * p ≤ y ∧ y < y * ((2 ^ 64 - 1) / p) / 2 ^ 64 * p + 2 * p := by
  have h1 := Nat.div_add_mod (2 ^ 64 - 1) p
  have h2 := Nat.mod_lt (2 ^ 64 - 1) hp
  generalize (2 ^ 64 - 1) / p = t at *
  generalize (2 ^ 64 - 1) % p = s at *
  have h3 := Nat.div_add_mod (y * t) (2 ^ 64)
  have h4 := Nat.mod_lt (y * t) (show 0 < 2 ^ 64 by norm_num)
  generalize y * t / 2 ^ 64 = q at *
  generalize y * t % 2 ^ 64 = e at *
  have k : 2 ^ 64 * y = 2 ^ 64 * (q * p) + (e * p + y * (s + 1)) := by
    calc 2 ^ 64 * y = y * (p * t + s + 1) := by rw [h1]; ring
      _ = (y * t) * p + y * (s + 1) := by ring
      _ = _ := by rw [← h3]; ring
  have k1 : e * p < 2 ^ 64 * p := Nat.mul_lt_mul_of_pos_right h4 hp
  have k2 : y * (s + 1) ≤ 2 ^ 64 * p := Nat.mul_le_mul hy.le h2
  constructor <;> omega
@[step] theorem residue_spec (x : I64) (p reciprocal : U64) (hp : 2 < p.val) (hp' : p.val < 2 ^ 30)
    (hr : reciprocal.val = (2 ^ 64 - 1) / p.val) (hx : |x.val| < 2 ^ 62) :
    opening.residue x p reciprocal ⦃ r => (r.val : ℤ) = x.val % p.val ⦄ := by
  unfold opening.residue
  simp only [lift, bind_tc_ok]
  have d1 := Nat.div_add_mod (2 ^ 64 - 1) p.val
  have d2 := Nat.mod_lt (2 ^ 64 - 1) (show 0 < p.val by omega)
  rw [← hr] at d1
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have m1 : 4 * (i2.val * p.val) = p.val * (4 * i2.val) := by ring
  have m2 : p.val * (4 * i2.val) ≤ p.val * (reciprocal.val + 4) := Nat.mul_le_mul_left _ (by omega)
  have m3 : p.val * (reciprocal.val + 1) ≤ p.val * (4 * i2.val) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add] at m2 m3
  have : i2.val * p.val ≤ U64.max := by rw [U64.max_eq]; omega
  step as ⟨i3, h3⟩
  rw [abs_lt] at hx
  generalize hy : core.num.U64.wrapping_add (IScalar.hcast .U64 x) i3 = y
  have vy : (y.val : ℤ) = x.val + i3.val := by
    rw [← hy, core.num.U64.wrapping_add_val_eq, IScalar.hcast_val_eq, sz64]
    simp only [UScalarTy.numBits]
    omega
  have by' := lt64 y
  have br := lt64 reciprocal
  have hm : y.val * reciprocal.val < 18446744073709551616 * 18446744073709551616 := Nat.mul_lt_mul'' by' br
  step as ⟨i7, h7⟩
  rw [Nat.shiftRight_eq_div_pow, core.num.U128.wrapping_mul_val_eq, up128, up128, sz128, Nat.mod_eq_of_lt (by omega)] at h7
  obtain ⟨lo, hi⟩ := barrett_bound by' (show 0 < p.val by omega)
  rw [← hr, ← h7] at lo hi
  have hq : (UScalar.cast .U64 i7).val = i7.val := by rw [down64]; omega
  generalize hrest : UScalar.cast .U32 (core.num.U64.wrapping_sub y (core.num.U64.wrapping_mul (UScalar.cast .U64 i7) p)) = rest
  have vr : rest.val = y.val - i7.val * p.val := by
    rw [← hrest, down32, core.num.U64.wrapping_sub_val_eq, core.num.U64.wrapping_mul_val_eq, hq, sz64]
    omega
  step as ⟨r, er⟩
  have hr2 : r.val = rest.val % p.val := by
    rw [er, min32, core.num.U32.wrapping_sub_val_eq, down32, sz32, mod_two (a := rest.val) (m := p.val) (by omega)]
    split_ifs <;> omega
  have : (rest.val : ℤ) = x.val + (p.val : ℤ) * (i2.val - i7.val) := by
    have : (rest.val : ℤ) + i7.val * p.val = y.val := by exact_mod_cast (show rest.val + i7.val * p.val = y.val by omega)
    have h3' : (i3.val : ℤ) = i2.val * p.val := by exact_mod_cast h3
    linear_combination this + vy + h3'
  rw [hr2, Int.natCast_mod, this, Int.add_mul_emod_self_left]

end Refine.GraupelFhe
