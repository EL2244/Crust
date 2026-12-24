import Refine.GlazeJoined.Proof.Defs
import Rust.GlazeJoinedKeys.Funs.Wire
import Rust.Std.Spec
import Mathlib.Tactic.NormNum.Prime
/-! # Modulo the prime of the responses -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)

theorem prime_P : wire.prime.P = ok 1048573#u64 := by
  unfold wire.prime.P rows.RESPONSE_PRIME; rfl
theorem prime_LOW : wire.prime.LOW ⦃ r => r.val = 2 ^ 20 - 1 ⦄ := by
  unfold wire.prime.LOW
  step as ⟨i, hi⟩
  have : i.val = 2 ^ 20 := by rw [hi]; simp [U64.size, U64.numBits]
  step*
instance prime_fact : Fact (Nat.Prime 1048573) := ⟨by norm_num⟩
theorem reduce_spec (x : U64) : wire.prime.reduce x ⦃ r => r.val = x.val % 1048573 ⦄ := by
  have hx : x.val < 2 ^ 64 := x.hBounds
  obtain ⟨low, el, hl⟩ := spec_imp_exists prime_LOW
  unfold wire.prime.reduce
  simp only [el, prime_P, bind_tc_ok]
  step as ⟨i, hi⟩; rw [Nat.shiftRight_eq_div_pow] at hi
  step as ⟨i1, e1⟩; step as ⟨i3, e3⟩
  have f3 : i3.val = x.val % 2 ^ 20 := by rw [e3]; exact Scalar.and_low hl
  step as ⟨a, ea⟩
  step as ⟨i4, e4⟩; rw [Nat.shiftRight_eq_div_pow] at e4
  step as ⟨i5, e5⟩; step as ⟨i7, e7⟩
  have f7 : i7.val = a.val % 2 ^ 20 := by rw [e7]; exact Scalar.and_low hl
  step as ⟨b, eb⟩
  step as ⟨i8, e8⟩; rw [Nat.shiftRight_eq_div_pow] at e8
  step as ⟨i9, e9⟩; step as ⟨i11, e11⟩
  have f11 : i11.val = b.val % 2 ^ 20 := by rw [e11]; exact Scalar.and_low hl
  step as ⟨c, ec⟩
  have hc : c.val < 2 * 1048573 ∧ c.val % 1048573 = x.val % 1048573 := by omega
  obtain ⟨o1, o2⟩ := Glaze.over_sub c 1048573#u64
  generalize core.num.U64.overflowing_sub c 1048573#u64 = o at o1 o2
  obtain ⟨less, borrow⟩ := o
  dsimp only at o1 o2
  simp only [lift, bind_tc_ok, core.hint.black_box]
  step as ⟨m, hm⟩
  have em : (1048573#u64 &&& m).val = if c.val < 1048573 then 1048573 else 0 := by
    refine (Scalar.Mask.of_val (c := c.val < 1048573) ?_).and_right _
    rw [hm, o2]; by_cases k : c.val < 1048573 <;> simp [k, UScalar.cast_fromBool] <;> rfl
  rw [UScalar.cast_val_eq, core.num.U64.wrapping_add_val_eq, Scalar.size_eq, em, o1]
  show (((c.val + (2 ^ 64 - 1048573)) % 2 ^ 64 + _) % 2 ^ 64) % 2 ^ 32 = _
  split_ifs <;> omega
theorem reduce_signed_spec (x : I64) (h : |x.val| < 2 ^ 61) : wire.prime.reduce_signed x ⦃ r => (r.val : ℤ) = x.val % 1048573 ⦄ := by
  rw [abs_lt] at h
  unfold wire.prime.reduce_signed
  simp only [prime_P, bind_tc_ok]
  step as ⟨i, hi⟩
  have ei : i.val = 1048573 * 2 ^ 42 := by rw [hi]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
  step as ⟨j, hj⟩
  have ej : j.val = 1048573 * 2 ^ 42 := by rw [hj, UScalar.hcast_val_eq, ei]; decide
  step as ⟨k, hk⟩
  have ek : k.val = x.val + 1048573 * 2 ^ 42 := by
    rw [hk, core.num.I64.wrapping_add_val_eq, ej, Int.bmod_def]; split_ifs <;> omega
  step as ⟨m, hm⟩
  have em : (m.val : ℤ) = k.val % 2 ^ 64 := by rw [hm, IScalar.hcast_val_eq]; simp; omega
  exact spec_mono (reduce_spec m) fun r hr => by omega
theorem prime_mul_spec (a b : U32) : wire.prime.mul a b ⦃ r => r.val = a.val * b.val % 1048573 ⦄ := by
  unfold wire.prime.mul
  step as ⟨i, hi⟩; step as ⟨j, hj⟩
  have ei : i.val = a.val := by scalar_tac
  have ej : j.val = b.val := by scalar_tac
  have : i.val * j.val ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  step as ⟨k, hk⟩
  exact spec_mono (reduce_spec k) fun r hr => by rw [hr, hk, ei, ej]
theorem prime_inverse_spec (x : I64) (h : |x.val| < 2 ^ 61) : wire.prime.inverse x ⦃ r => r.val < 1048573 ∧ (r.val : Residue) = (x.val : Residue)⁻¹ ⦄ := by
  unfold wire.prime.inverse
  step with reduce_signed_spec x h as ⟨b, hb⟩
  simp only [prime_P, bind_tc_ok]
  step as ⟨e, he⟩
  have eb : (b.val : Residue) = (x.val : Residue) := by rw [← Int.cast_natCast, hb]; exact ZMod.intCast_mod _ 1048573
  have inv : (x.val : Residue) ^ 1048571 = (x.val : Residue)⁻¹ := by
    by_cases z : (x.val : Residue) = 0
    · rw [z]; simp
    · exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact ZMod.pow_card_sub_one_eq_one z)
  have mul (u v : U32) : wire.prime.mul u v ⦃ r => r.val < 1048573 ∧ (r.val : Residue) = u.val * v.val ⦄ :=
    spec_mono (prime_mul_spec u v) fun r hr => ⟨hr ▸ Nat.mod_lt _ (by norm_num), by rw [hr, ZMod.natCast_mod, Nat.cast_mul]⟩
  unfold wire.prime.inverse_loop
  refine loop.spec_decr_nat (fun s => s.2.1.val) (fun s => s.2.2.val < 1048573 ∧
    (s.2.2.val : Residue) * (s.1.val : Residue) ^ s.2.1.val = (x.val : Residue)⁻¹) _ _ _ ?_ ⟨by simp, by simp [eb, he, inv]⟩
  rintro ⟨u, n, acc⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold wire.prime.inverse_loop.body
  split
  · step as ⟨i, hi⟩
    have ei : i.val = n.val % 2 := by rw [hi]; exact Scalar.and_low (k := 1) rfl
    refine spec_bind (Pₘ := fun a => a.val < 1048573 ∧ (a.val : Residue) = acc.val * (u.val : Residue) ^ (n.val % 2)) ?_ fun a ha => ?_
    · split
      · rw [show n.val % 2 = 1 by scalar_tac, pow_one]; exact mul acc u
      · rw [show n.val % 2 = 0 by scalar_tac]; simpa using h1
    · step with mul u u as ⟨v, hv, hv'⟩
      step as ⟨m, hm⟩
      rw [Nat.shiftRight_eq_div_pow] at hm
      refine ⟨ha.1, ?_, by scalar_tac⟩
      rw [ha.2, hv', ← h2, hm, ← pow_two, ← pow_mul, mul_assoc, ← pow_add, pow_one, Nat.mod_add_div]
  · have : n.val = 0 := by scalar_tac
    exact (spec_ok _).2 ⟨h1, by simpa [this] using h2⟩
theorem prime_centre_spec (x : U32) (h : x.val < 1048573) : wire.prime.centre x ⦃ r => r.val = (x.val : Residue).valMinAbs ⦄ := by
  have c : (UScalar.hcast .I64 x).val = x.val := by rw [UScalar.hcast_val_eq, Int.bmod_def]; simp only [IScalarTy.I64_numBits_eq]; split_ifs <;> omega
  have v : (x.val : Residue).val = x.val := ZMod.val_cast_of_lt h
  unfold wire.prime.centre
  simp only [prime_P, bind_tc_ok]
  step as ⟨i, hi⟩; step as ⟨j, hj⟩
  have ei : i.val = x.val := by scalar_tac
  rw [ZMod.valMinAbs_def_pos, v]
  split
  · step as ⟨a, ha⟩; step as ⟨b, hb⟩
    have eb : b.val = 1048573 := by rw [hb]; decide
    step as ⟨r, hr⟩
    rw [if_neg (by scalar_tac), hr, ha, c, eb]; rfl
  · rw [spec_ok, if_pos (by scalar_tac), c]

end Refine.GlazeJoined
