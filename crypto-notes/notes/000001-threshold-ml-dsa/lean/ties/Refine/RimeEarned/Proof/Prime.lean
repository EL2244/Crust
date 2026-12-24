import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Signed
import Refine.RimeEarned.Proof.Fixed.Words
/-! # Arithmetic modulo p' -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Fx Rust.Scalar
theorem prime_val : prime.PRIME ⦃ r => r.val = prime ⦄ := by
  unfold prime.PRIME
  step as ⟨i, hi, _⟩
  have hi : i.val = 2 ^ 20 := by rw [hi]; simp [U32.size, U32.numBits]
  step as ⟨r, hr⟩
  rw [hr, hi]; rfl
namespace Modp
theorem p_spec : prime.P ⦃ r => r.val = 1048573 ⦄ := by
  unfold prime.P
  refine spec_bind prime_val fun i hi => (spec_ok _).2 ?_
  rw [UScalar.cast_val_eq, hi]; rfl
/-- A fold keeps the residue. -/
theorem fold_spec (a : U64) : prime.fold a ⦃ r => r.val = a.val / 2 ^ 20 * 3 + a.val % 2 ^ 20 ∧ r.val % 1048573 = a.val % 1048573 ⦄ := by
  have := lt64 a
  unfold prime.fold prime.LOW
  refine spec_bind (shr64 _ _ 20 rfl (by omega)) fun i hi => ?_
  simp only [lift, bind_tc_ok, bind_assoc_eq]
  refine spec_bind (shl64 _ _ 20 rfl (by omega)) fun j hj => ?_
  replace hj : j.val = 2 ^ 20 := hj
  step as ⟨m, hm⟩
  have three : (3#u64).val = 3 := rfl
  have e : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul i 3#u64) (a &&& m)).val = a.val / 2 ^ 20 * 3 + a.val % 2 ^ 20 := by
    rw [wadd64, wmul64, and_low (k := 20) (by omega), hi, three]; omega
  refine ⟨e, ?_⟩
  rw [e, ← Nat.add_mul_mod_self_left _ 1048573 (a.val / 2 ^ 20)]
  congr 1; omega
end Modp
open Modp
theorem reduce_spec (a : U64) : prime.reduce a ⦃ r => r.val = a.val % prime ⦄ := by
  have := lt64 a
  unfold prime.reduce
  refine spec_bind (fold_spec a) fun i ⟨e0, m0⟩ => spec_bind (fold_spec i) fun i1 ⟨e1, m1⟩ => spec_bind (fold_spec i1) fun i2 ⟨e2, m2⟩ => ?_
  have l2 : i2.val < 2 * 1048573 := by omega
  have m : i2.val % 1048573 = a.val % prime := by rw [m2, m1, m0]; rfl
  clear e0 e1 e2 m0 m1 m2
  refine spec_bind p_spec fun p hp => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (shr64 _ _ 63 rfl (by omega)) fun s hs => ?_
  step as ⟨b, hb⟩
  step as ⟨n, hn⟩
  refine spec_bind p_spec fun p' hp' => (spec_ok _).2 ?_
  rw [wsub64, hp] at hs
  have hs : s.val = if i2.val < 1048573 then 1 else 0 := by split <;> omega
  have k : Mask n (i2.val < 1048573) := Mask.of_val (by rw [hn, hb, hs]; split <;> rfl)
  rw [UScalar.cast_val_eq, wadd64, wsub64, k.and_right, hp, hp', ← m]
  show _ % 2 ^ 32 = _
  split <;> omega
theorem reduce_signed_spec (a : I64) (h : |a.val| < 2 ^ 61) : prime.reduce_signed a ⦃ r => (r.val : ℤ) = a.val % prime ⦄ := by
  rw [abs_lt] at h
  unfold prime.reduce_signed
  refine spec_bind p_spec fun p hp => spec_bind (shl64 _ _ 42 rfl (by omega)) fun i hi => ?_
  replace hi : i.val = 1048573 * 2 ^ 42 := by rw [hi, hp]; rfl
  simp only [lift, bind_tc_ok]
  have e : (UScalar.hcast .I64 i).val = 1048573 * 2 ^ 42 := by rw [UScalar.hcast_val_eq, hi]; rfl
  have s := Signed.add64 a (UScalar.hcast .I64 i) (by rw [e, abs_lt]; omega)
  rw [e] at s
  generalize core.num.I64.wrapping_add _ _ = w at s ⊢
  have d : ((IScalar.hcast .U64 w).val : ℤ) = w.val := by
    rw [IScalar.hcast_val_eq]; show ((_ % 2 ^ 64 : ℤ).toNat : ℤ) = _; omega
  refine spec_mono (reduce_spec _) fun r hr => ?_
  rw [hr, Int.natCast_mod, d, s]
  exact Int.add_mul_emod_self_left _ _ _
theorem prime_mul_spec (a b : U32) : prime.mul a b ⦃ r => r.val = a.val * b.val % prime ⦄ := by
  unfold prime.mul
  simp only [lift, bind_tc_ok]
  refine spec_mono (reduce_spec _) fun r hr => ?_
  have : a.val * b.val < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' a.hBounds b.hBounds
  rw [hr, wmul64, core.convert.num.FromU64U32.from_val_eq, core.convert.num.FromU64U32.from_val_eq, Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)]
theorem prime_inverse_spec (a : U32) : prime.inverse a ⦃ r => r.val = a.val ^ (prime - 2) % prime ⦄ := by
  unfold prime.inverse prime.inverse_loop
  refine spec_bind p_spec fun p hp => ?_
  step as ⟨e, he⟩
  have he : e.val = prime - 2 := by rw [he, hp]; rfl
  rw [← he]
  generalize hT : a.val ^ e.val % prime = T
  have p1 : 1 < prime := by decide
  refine loop.spec_decr_nat (fun s => s.2.1.val) (fun s => s.2.2.val < prime ∧ s.2.2.val * s.1.val ^ s.2.1.val % prime = T) _ _ _ ?_
    ⟨p1, by rw [← hT]; show 1 * _ % _ = _; rw [one_mul]⟩
  rintro ⟨base, e, acc⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold prime.inverse_loop.body
  split
  swap
  · next c =>
    have : e.val = 0 := by scalar_tac
    rw [this, pow_zero, mul_one, Nat.mod_eq_of_lt h1] at h2
    exact (spec_ok _).2 h2
  next c =>
  have c : 0 < e.val := by scalar_tac
  simp only [lift, bind_tc_ok]
  have low : (e &&& 1#u64).val = e.val % 2 ^ 1 := and_low (k := 1) rfl
  refine spec_bind (Pₘ := fun u : U32 => u.val < prime ∧ u.val % prime = acc.val * base.val ^ (e.val % 2) % prime) ?_ fun u ⟨u1, u2⟩ => ?_
  · split
    · next d =>
      rw [d] at low
      refine spec_mono (prime_mul_spec acc base) fun r hr => ⟨hr ▸ Nat.mod_lt _ (by omega), ?_⟩
      rw [hr, Nat.mod_mod, show e.val % 2 = 1 from low.symm, pow_one]
    · next d =>
      have : e.val % 2 = 0 := by
        by_contra k
        exact d (UScalar.eq_of_val_eq (by rw [low]; show _ = 1; omega))
      exact (spec_ok _).2 ⟨h1, by rw [this, pow_zero, mul_one]⟩
  refine spec_bind (prime_mul_spec base base) fun b hb => spec_bind (shr64 _ _ 1 rfl (by omega)) fun f hf => (spec_ok _).2 ⟨⟨u1, ?_⟩, show f.val < e.val by omega⟩
  show u.val * b.val ^ f.val % prime = T
  rw [← h2, Nat.mul_mod, u2, hb, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, hf, ← sq, ← pow_mul, mul_assoc, ← pow_add]
  congr 3; omega
end Refine.RimeEarned
