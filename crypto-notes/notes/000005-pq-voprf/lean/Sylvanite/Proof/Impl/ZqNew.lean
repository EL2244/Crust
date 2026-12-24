import Sylvanite.Proof.Impl.ZqMul
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {z : zq.Zq} {q : ℕ}

theorem pow2_spec (m : U64) (k : U32) (h1 : 1 < m.val) (h2 : m.val < 2 ^ 63) :
    zq.pow2 m k ⦃ r => r.val = 2 ^ k.val % m.val ⦄ := by
  unfold zq.pow2 zq.pow2_loop
  have := u64_max
  apply loop.spec_decr_nat (fun (p : U64 × U32) => k.val - p.2.val)
    (fun p => p.2.val ≤ k.val ∧ p.1.val = 2 ^ p.2.val % m.val)
  · rintro ⟨r, i⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    unfold zq.pow2_loop.body
    have : r.val < m.val := a2 ▸ Nat.mod_lt _ (by omega)
    split
    · have : i.val < k.val := by scalar_tac
      step as ⟨j, hj⟩
      step as ⟨r1, hr1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hr1, hj, a2, hi1, pow_succ, mul_comm _ 2, Nat.mul_mod_mod]
    · simp only [WP.spec_ok]
      rw [a2, show i.val = k.val by scalar_tac]
  · exact ⟨by simp, by simp [Nat.mod_eq_of_lt h1]⟩

theorem tw2_spec (m : U64) (k : U32) (h1 : 1 < m.val) (h2 : m.val < 2 ^ 63) (hk : k.val ≤ 64) :
    zq.tw2 m k ⦃ t => Tw.Rep m.val t (2 ^ k.val) ⦄ := by
  unfold zq.tw2
  step as ⟨i, hi⟩
  step with pow2_spec as ⟨a, ha⟩
  step as ⟨j, hj⟩
  step with pow2_spec as ⟨b, hb⟩
  exact ⟨ha ▸ Nat.mod_lt _ (by omega), hb ▸ Nat.mod_lt _ (by omega),
    by rw [ha, hi, ZMod.natCast_mod, pow_add]; push_cast; ring,
    by rw [hb, hj, ZMod.natCast_mod, pow_add]; push_cast; ring⟩

theorem inv32_spec (m : U64) (hm : m.val % 2 = 1) :
    zq.inv32 m ⦃ r => r.val < 2 ^ 32 ∧ r.val * m.val % 2 ^ 32 = 1 ⦄ := by
  unfold zq.inv32 zq.inv32_loop
  apply loop.spec_decr_nat (fun (p : U64 × I32) => 5 - p.2.val.toNat)
    (fun p => 0 ≤ p.2.val ∧ p.2.val ≤ 5 ∧ p.1.val < 2 ^ 32 ∧
      1 - (p.1.val : ZMod (2 ^ 32)) * m.val = (1 - m.val) ^ 2 ^ p.2.val.toNat)
  · rintro ⟨x, i⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4 ⊢
    unfold zq.inv32_loop.body
    split
    · have : i.val < 5 := by scalar_tac
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step with m32_spec as ⟨x1, h4⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      have e1 : (i1.val : ZMod (2 ^ 32)) = (m.val * x.val : ℕ) := by
        rw [h1, wmul, ZMod.natCast_eq_natCast_iff']; omega
      have e2 : ((i2.val + i1.val : ℕ) : ZMod (2 ^ 32)) = (2 : ℕ) := by
        have := u64_lt i1
        rw [h2, wsub, ZMod.natCast_eq_natCast_iff', show (2#u64).val = 2 by rfl]; omega
      have e3 : (x1.val : ZMod (2 ^ 32)) = (x.val * i2.val : ℕ) := by
        rw [h4, h3, wmul, ZMod.natCast_eq_natCast_iff']; omega
      rw [show j.val.toNat = i.val.toNat + 1 by omega, pow_succ 2 i.val.toNat, pow_mul, ← a4]
      rw [Nat.cast_mul] at e1 e3
      rw [Nat.cast_add, Nat.cast_ofNat] at e2
      rw [e3, show (i2.val : ZMod (2 ^ 32)) = 2 - m.val * x.val by rw [← e1, ← e2]; ring]
      ring
    · simp only [WP.spec_ok]
      refine ⟨a3, ?_⟩
      rw [show i.val.toNat = 5 by scalar_tac] at a4
      obtain ⟨k, hk⟩ : ∃ k, m.val = 2 * k + 1 := ⟨m.val / 2, by omega⟩
      have z0 : ((1 : ZMod (2 ^ 32)) - m.val) ^ 2 ^ 5 = 0 := by
        have : ((2 ^ 32 : ℕ) : ZMod (2 ^ 32)) = 0 := ZMod.natCast_self _
        rw [Nat.cast_pow, Nat.cast_ofNat] at this
        rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
        linear_combination (k : ZMod (2 ^ 32)) ^ 32 * this
      have : ((x.val * m.val : ℕ) : ZMod (2 ^ 32)) = (1 : ℕ) := by
        rw [Nat.cast_mul, Nat.cast_one]; linear_combination -a4 - z0
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  · exact ⟨by simp, by simp, by simp, by simp⟩

theorem bitlen_spec (m : U64) (hm : 0 < m.val) :
    zq.bitlen m ⦃ r => 2 ^ (r.val - 1) ≤ m.val ∧ m.val < 2 ^ r.val ⦄ := by
  unfold zq.bitlen zq.bitlen_loop
  apply loop.spec_decr_nat (fun (p : U32 × U64) => p.2.val)
    (fun p => p.2.val = m.val / 2 ^ p.1.val ∧ 2 ^ (p.1.val - 1) ≤ m.val)
  · rintro ⟨b, x⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    unfold zq.bitlen_loop.body
    have hp : 0 < 2 ^ b.val := by positivity
    split
    · have : 0 < x.val := by scalar_tac
      have l : 2 ^ b.val ≤ m.val := by
        by_contra c; rw [Nat.div_eq_of_lt (by omega)] at a1; omega
      have : b.val < 64 := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (l.trans_lt (u64_lt m))
      step with shr_spec 1 as ⟨x1, h1⟩
      step as ⟨b1, h2⟩
      refine ⟨by rw [h1, a1, h2, Nat.div_div_eq_div_mul, ← pow_add], by rw [h2]; exact l, by omega⟩
    · simp only [WP.spec_ok]
      refine ⟨a2, ?_⟩
      have : m.val / 2 ^ b.val = 0 := by scalar_tac
      exact (Nat.div_eq_zero_iff_lt hp).1 this
  · exact ⟨by simp, by simp; omega⟩

/-- `Zq::new` succeeds on every supported modulus and gives the right constants. -/
@[step]
theorem new_spec (m : U64) (h : QOk m.val) : zq.Zq.new m ⦃ z => Zq.WF z m.val ⦄ := by
  unfold zq.Zq.new
  have := h.lt; have := h.gt; have := h.odd
  step with bitlen_spec as ⟨b, b1, b2⟩
  have hb : b.val - 1 < 48 := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (b1.trans_lt h.lt)
  step with shr_spec 32 as ⟨c, hc⟩
  step with inv32_spec as ⟨qi, q1, q2⟩
  step as ⟨s, hs⟩
  step as ⟨p, hp⟩
  have : 2 ^ s.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have ep : p.val = 2 ^ s.val := by
    rw [hp, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U64.size, U64.numBits]; omega
  step as ⟨mu, hmu⟩
  step with tw2_spec as ⟨t1, h1⟩
  step with tw2_spec as ⟨t2, h2⟩
  step with tw2_spec as ⟨t3, h3⟩
  step with tw2_spec as ⟨t4, h4⟩
  refine ⟨h, rfl, b1, b2, ?_, hc, q1, q2, by rw [hmu, ep, hs], h1, h2, h3, h4⟩
  simp only [decide_eq_true_eq]
  constructor <;> intro e <;> scalar_tac

theorem mask_cases {i m : U64} {x : ℕ} (hx : x < 2 ^ 64) (hi : i.val = x / 2 ^ 63)
    (hm : m = core.num.U64.wrapping_sub 0#u64 i) :
    (x < 2 ^ 63 ∧ m.val = 0) ∨ (2 ^ 63 ≤ x ∧ m.val = 2 ^ 64 - 1) := by
  rw [hm, wsub, show (0#u64).val = 0 by rfl]; omega

theorem val_not (x : U64) : (~~~ x).val = 2 ^ 64 - 1 - x.val := BitVec.toNat_not

theorem xor_ones {x : ℕ} (hx : x < 2 ^ 64) : x ^^^ (2 ^ 64 - 1) = 2 ^ 64 - 1 - x := by
  have := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNatLT x hx))
  simpa only [BitVec.toNat_xor, BitVec.toNat_not, BitVec.toNat_allOnes, BitVec.toNat_ofNatLT] using this

@[step]
theorem from_i64_spec (h : Zq.WF z q) (x : I64) :
    z.from_i64 x ⦃ r => r.val < q ∧ (r.val : ZMod q) = (x.val : ZMod q) ⦄ := by
  unfold zq.Zq.from_i64 sylvanite_ct.wasm_barrier64
  simp only [bind_tc_ok, lift]
  have hu := IScalar.hcast_val_eq .U64 x
  generalize IScalar.hcast .U64 x = u at *
  simp only [UScalarTy.numBits] at hu
  have : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := by scalar_tac
  step with shr_spec 63 as ⟨i, hi⟩
  generalize hm : core.num.U64.wrapping_sub 0#u64 i = m
  step with reduce_spec h as ⟨r, r1, r2⟩
  step with neg_spec h as ⟨n, n1, n2⟩
  rw [wsub, UScalar.val_xor] at r2
  simp only [UScalar.val_or, UScalar.val_and, val_not]
  rcases mask_cases (u64_lt u) hi hm.symm with ⟨a, b⟩ | ⟨a, b⟩
  · rw [show u.val ^^^ m.val = u.val by rw [b, Nat.xor_zero]] at r2
    rw [b, Nat.sub_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.and_zero, Nat.or_zero,
      Nat.mod_eq_of_lt (u64_lt r)]
    refine ⟨r1, ?_⟩
    rw [r2, b, show (u.val + (2 ^ 64 - 0)) % 2 ^ 64 = u.val by omega, ← Int.cast_natCast,
      show (u.val : ℤ) = x.val by omega]
  · rw [b, xor_ones (u64_lt u)] at r2
    rw [b, Nat.sub_self, Nat.and_two_pow_sub_one_eq_mod, Nat.and_zero, Nat.zero_or,
      Nat.mod_eq_of_lt (u64_lt n)]
    refine ⟨n1, ?_⟩
    rw [n2, r2, ← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega

@[step]
theorem centre_spec (h : Zq.WF z q) (a : U64) (ha : a.val < q) :
    z.centre a ⦃ r => r.val = (a.val : ZMod q).valMinAbs ⦄ := by
  unfold zq.Zq.centre
  simp only [bind_tc_ok, lift]
  have := h.lt; have := h.gt; have hq := h.q_eq
  have : NeZero q := ⟨by omega⟩
  step with shr_spec 1 as ⟨i, hi⟩
  have ht := wsub i a
  generalize core.num.U64.wrapping_sub i a = t at *
  step as ⟨m, hm⟩
  have c (y : U64) (hy : y.val < 2 ^ 63) : (UScalar.hcast .I64 y).val = y.val := by
    rw [UScalar.hcast_val_eq]; simp only [IScalarTy.numBits]
    apply Int.bmod_eq_of_le <;> omega
  have e1 := c a (by omega)
  have e2 := c m (by split_ifs at hm <;> omega)
  have := u64_lt t
  rw [ZMod.valMinAbs_def_pos, ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  split_ifs at hm
  all_goals
    step as ⟨r, hr⟩
    split_ifs <;> omega

end Sylvanite.Impl
