import Refine.Nilas.Statement.Parts
import Refine.Nilas.Proof.Ring
/-! # Words: rounding to b bits, lengths, and the coefficients of a rotation -/
namespace Refine.Nilas
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar nilas Refine.Flurry

/-- A coefficient of `X^g v`, for one polynomial whose coefficients `f` gives. -/
theorem rot_one {S : Type} [CommRing S] (g : ℕ) (hg : g < 512) (v : Vec 1 S) (f : ℕ → S)
    (hv : ∀ k : Fin (1 * 256), v k = f k.val) (k : Fin (1 * 256)) :
    rot (g : ZMod 512) v k = if g % 256 ≤ k.val then (if 256 ≤ g then -f (k.val - g % 256) else f (k.val - g % 256))
      else (if 256 ≤ g then f (256 + k.val - g % 256) else -f (256 + k.val - g % 256)) := by
  have hk : k.val < 256 := k.isLt
  have hgv : (g : ZMod 512).val = g := ZMod.val_natCast_of_lt hg
  have hd : k.divNat.val = 0 := by have := k.divNat.isLt; omega
  have hm : k.modNat.val = k.val := by rw [Fin.coe_modNat]; omega
  have hs (e : Fin 256) : (k.modNat - e).val = (256 - e.val + k.val) % 256 := by rw [Fin.sub_def, hm]
  simp only [rot, scale, ringMul, hgv, hv, finProdFinEquiv_apply_val, hd, hs, Fin.le_def, hm, mul_zero, add_zero]
  rw [Finset.sum_eq_single (⟨(256 + k.val - g % 256) % 256, Nat.mod_lt _ (by norm_num)⟩ : Fin 256)]
  · dsimp only
    split_ifs <;> first
      | omega
      | (rw [show (256 + k.val - g % 256) % 256 = k.val - g % 256 by omega]; simp)
      | (rw [show (256 + k.val - g % 256) % 256 = 256 + k.val - g % 256 by omega]; simp)
  · intro e _ he
    have he' : e.val ≠ (256 + k.val - g % 256) % 256 := fun h => he (Fin.ext h)
    have := e.isLt
    rw [if_neg (show ¬ g = _ by omega), if_neg (show ¬ g = _ by omega)]
    simp
  · simp

theorem pow_bits {b : ℕ} (hb : b ≤ 23) : 2 ^ b ≤ 8388608 := Nat.pow_le_pow_right (by norm_num) hb

@[step] theorem negated_spec (g : U16) (h : g.val < 512) : vector.negated g ⦃ r => r.val = (g.val + 256) % 512 ⦄ := by
  unfold vector.negated
  step as ⟨i, ei⟩
  step as ⟨r, er⟩
  simp_all

@[step] theorem packed_len_spec (n : Usize) (b : U32) (hb : 1 ≤ b.val) (h : 32 * n.val * b.val ≤ Usize.max) :
    vector.packed_len n b ⦃ r => r.val = 32 * n.val * b.val ⦄ := by
  unfold vector.packed_len
  have : 32 * n.val ≤ Usize.max := le_trans (Nat.le_mul_of_pos_right _ hb) h
  step as ⟨i, ei⟩
  step as ⟨i1, ei1⟩
  have : i1.val = b.val := by rw [ei1]; simp
  step as ⟨r, er⟩
  · rw [ei, this]; exact h
  · rw [er, ei, this]

@[step] theorem dec_spec (x b : U32) (hb : b.val ≤ 23) (hx : x.val < 2 ^ b.val) :
    vector.dec x b ⦃ r => r.val = dec b.val x.val ∧ r.val < q ⦄ := by
  unfold vector.dec
  have hB := pow_bits hb
  have s64 : U64.size = 18446744073709551616 := by simp [U64.size, U64.numBits]
  have hq : (UScalar.cast .U64 mldsa.ring.Q).val = 8380417 := by simp [UScalar.cast_val_eq, Q_val]
  simp only [lift, bind_tc_ok]
  step as ⟨i1, e1⟩
  step as ⟨i4, e4, _⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7, _⟩
  have h2 : (UScalar.cast .U64 x).val = x.val := by simp
  rw [Nat.shiftLeft_eq, one_mul, s64, Nat.mod_eq_of_lt (by omega)] at e4
  rw [Nat.shiftRight_eq_div_pow, e6, core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, core.num.U64.wrapping_mul,
    UScalar.wrapping_mul_val_eq, e1, hq, h2, e4, Refine.Mldsa.size64, Nat.mod_eq_of_lt (a := 2 * 8380417 * x.val) (by omega),
    Nat.mod_eq_of_lt (by omega)] at e7
  have hlt : i7.val < 8380417 := by
    rw [e7, Nat.div_lt_iff_lt_mul (by positivity), pow_succ]; omega
  have hc : (UScalar.cast .U32 i7).val = i7.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  exact ⟨by rw [hc, e7, dec, q_val], by rw [hc, q_val]; exact hlt⟩

@[step] theorem enc_spec (x b : U32) (hx : x.val < q) (hb : b.val ≤ 23) :
    vector.enc x b ⦃ r => r.val = enc b.val x.val ⦄ := by
  unfold vector.enc
  have hB := pow_bits hb
  rw [q_val] at hx
  have s64 : U64.size = 18446744073709551616 := by simp [U64.size, U64.numBits]
  have s32 : U32.size = 4294967296 := by simp [U32.size, U32.numBits]
  have hq : (UScalar.cast .U64 mldsa.ring.Q).val = 8380417 := by simp [UScalar.cast_val_eq, Q_val]
  have h2 : (UScalar.cast .U64 x).val = x.val := by simp
  have hp : x.val * 2 ^ b.val ≤ 8380416 * 8388608 := Nat.mul_le_mul (by omega) hB
  simp only [lift, bind_tc_ok]
  step as ⟨i1, e1, _⟩
  rw [h2, Nat.shiftLeft_eq, s64, Nat.mod_eq_of_lt (by omega)] at e1
  generalize hn : core.num.U64.wrapping_add i1 4190208#u64 = n
  have en : n.val = x.val * 2 ^ b.val + 4190208 := by
    rw [← hn, core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, e1, Refine.Mldsa.size64]; simp; omega
  obtain ⟨lo, hi⟩ := Refine.Mldsa.barrett n.val (by omega)
  step as ⟨i2, e2, _⟩
  step as ⟨t, et, _⟩
  have e2' : i2.val = n.val / 2 ^ 22 := by rw [e2, Nat.shiftRight_eq_div_pow]
  have et' : t.val = n.val / 2 ^ 22 * 8396807 / 2 ^ 24 := by
    rw [et, Nat.shiftRight_eq_div_pow]
    simp only [core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, Refine.Mldsa.size64, e2']
    rw [Nat.mod_eq_of_lt (by simp; omega)]; rfl
  rw [← et'] at lo hi
  have em : (core.num.U64.wrapping_mul t (UScalar.cast .U64 mldsa.ring.Q)).val = t.val * 8380417 := by
    simp only [core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, Refine.Mldsa.size64, hq]; omega
  generalize hr : UScalar.cast .U32 (core.num.U64.wrapping_sub n
    (core.num.U64.wrapping_mul t (UScalar.cast .U64 mldsa.ring.Q))) = rest
  have er : rest.val = n.val - t.val * 8380417 := by
    rw [← hr, UScalar.cast_val_eq, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, em, Refine.Mldsa.size64]
    simp only [UScalarTy.numBits]; omega
  step as ⟨i8, e8, _⟩
  have e8' : i8.val = if rest.val < 8380417 then 1 else 0 := by
    rw [e8, core.num.U32.wrapping_sub, ← Q_val]
    exact top_of_sub rfl (by omega) (by rw [Q_val]; omega)
  have es : (1#u32 ^^^ i8).val = if rest.val < 8380417 then 0 else 1 := by
    rw [UScalar.val_xor, e8']; split_ifs <;> rfl
  have ec : (UScalar.cast .U32 t).val = t.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  step as ⟨i11, e11, _⟩
  rw [Nat.shiftLeft_eq, one_mul, s32, Nat.mod_eq_of_lt (by omega)] at e11
  have := Nat.one_le_two_pow (n := b.val)
  step as ⟨i12, e12⟩
  rw [and_low (k := b.val) (by rw [e12, e11]), core.num.U32.wrapping_add, UScalar.wrapping_add_val_eq, ec, es, Refine.Mldsa.size32, enc,
    q_val, pow_succ, show 2 ^ b.val * 2 * x.val = 2 * (x.val * 2 ^ b.val) by ring]
  congr 1
  split_ifs <;> omega

/-- A read of place i. -/
theorem read_spec {T : Type} [Inhabited T] {N : Usize} (w : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    w.index_usize i ⦃ x => x = w.val[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [ex, getElem!_pos]
theorem read_slice {T : Type} [Inhabited T] (w : Slice T) (i : Usize) (h : i.val < w.val.length) :
    w.index_usize i ⦃ x => x = w.val[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [ex, getElem!_pos]
/-- The mask of the low b bits. -/
theorem mask_spec {α : Type} (b : U32) (hb : b.val ≤ 23) (f : U32 → Result α) (P : α → Prop)
    (h : ∀ m : U32, m.val = 2 ^ b.val - 1 → f m ⦃ P ⦄) :
    (do let i ← 1#u32 <<< b
        let m ← i - 1#u32
        f m) ⦃ P ⦄ := by
  have hB := pow_bits hb
  have s32 : U32.size = 4294967296 := by simp [U32.size, U32.numBits]
  step as ⟨i, e, _⟩
  rw [Nat.shiftLeft_eq, one_mul, s32, Nat.mod_eq_of_lt (by omega)] at e
  have := Nat.one_le_two_pow (n := b.val)
  step as ⟨m, em⟩
  exact h m (by rw [em, e])
theorem modB_one (b : ℕ) (p : Words) (k : Fin (1 * 256)) : modB b 1 [p] k = ((p.val[k.val]!).val : ZMod (2 ^ b)) := by
  rw [modB, nat_one p (by have := k.isLt; omega)]
theorem polyOf_modB {n : ℕ} (b : ℕ) (v : List Words) (r : Fin n) : polyOf (modB b n v) r = modB b 1 [v[r.val]!] := by
  funext k
  have hk := k.isLt
  rw [modB_one, polyOf, modB, nat]
  simp only [finProdFinEquiv_apply_val, Fin.coe_modNat]
  rw [show (k.val % 256 + 256 * r.val) / 256 = r.val by omega, show (k.val % 256 + 256 * r.val) % 256 = k.val by omega]
/-- A value mod 2^32 and then mod 2^b is the value mod 2^b. -/
theorem cast_low {b : ℕ} (hb : b ≤ 23) (x : ℕ) : ((x % 4294967296 % 2 ^ b : ℕ) : ZMod (2 ^ b)) = x := by
  rw [Nat.mod_mod_of_dvd _ (show 2 ^ b ∣ 4294967296 from pow_dvd_pow 2 (show b ≤ 32 by omega)), ZMod.natCast_mod]
theorem K_val : suite.K = 6#usize := by unfold suite.K; rfl
theorem L_val : suite.L = 5#usize := by unfold suite.L; rfl

end Refine.Nilas
