import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Pick.Phase
open Common Moulin
noncomputable section
namespace Refine.Helped
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core

theorem q_i64 {i : I64} (h : i = UScalar.hcast IScalarTy.I64 field.Q) : i.val = 8380417 := by
  rw [h, UScalar.hcast_val_eq]; unfold field.Q
  rw [show IScalarTy.I64.numBits = 64 from rfl]; exact Int.bmod_eq_of_le (by norm_num) (by norm_num)
theorem p_shift {x : U64} {i2 : I128} (hx : x.val = 16476570255361)
    (h : i2.val = ((UScalar.hcast IScalarTy.I128 x).val <<< (19 : ℕ)).bmod I128.size) : i2.val = 16476570255361 * 2 ^ 19 := by
  have hP : (UScalar.hcast IScalarTy.I128 x).val = 16476570255361 := by
    rw [UScalar.hcast_val_eq, hx, show IScalarTy.I128.numBits = 128 from rfl]
    exact Int.bmod_eq_of_le (by norm_num) (by norm_num)
  rw [h, hP, show ((16476570255361 : ℤ) <<< (19 : ℕ)) = 16476570255361 * 2 ^ 19 from rfl]
  exact Int.bmod_eq_of_le (by norm_num [I128.size, I128.numBits]) (by norm_num [I128.size, I128.numBits])

theorem i128_of_i64 {i : I128} {e : I64} (h : i = IScalar.cast IScalarTy.I128 e) : i.val = e.val := by
  rw [h, IScalar.cast_val_eq]
  exact Int.bmod_eq_of_le (by have := e.hmin; simp [IScalarTy.numBits] at *; omega)
    (by have := e.hmax; simp [IScalarTy.numBits] at *; omega)
theorem q_shift {i2 i3 : I128} (h2 : i2 = UScalar.hcast IScalarTy.I128 field.Q)
    (h3 : i3.val = (i2.val <<< (40 : ℕ)).bmod I128.size) : i3.val = 8380417 * 2 ^ 40 := by
  have hq : i2.val = 8380417 := by
    rw [h2, UScalar.hcast_val_eq]; unfold field.Q
    rw [show IScalarTy.I128.numBits = 128 from rfl]; exact Int.bmod_eq_of_le (by norm_num) (by norm_num)
  rw [h3, hq, show ((8380417 : ℤ) <<< (40 : ℕ)) = 8380417 * 2 ^ 40 from rfl]
  exact Int.bmod_eq_of_le (by norm_num [I128.size, I128.numBits]) (by norm_num [I128.size, I128.numBits])

/-- residue gives -q x - d mod P. -/
@[step] theorem residue_spec (x : field.Fp) (d : I128) (hx : FpOk x) (hd : |d.val| < 2 ^ 62) :
    lift.residue x d ⦃ r => FpOk r ∧ fpOf r = -((q : Fp) * fpOf x) - (d.val : Fp) ⦄ := by
  unfold lift.residue lift.P
  step*
  · rw [p_shift x_post i2_post]; have := abs_lt.1 hd; scalar_tac
  · rw [p_shift x_post i2_post]; have := abs_lt.1 hd; scalar_tac
  · refine ⟨r_post, ?_⟩
    have h2 := p_shift x_post i2_post
    have h4 : (i4.val : ℤ) = d.val + 16476570255361 * 2 ^ 19 := by
      have := abs_lt.1 hd
      rw [i4_post, IScalar.hcast_val_eq, i3_post, h2]; simp; omega
    have hf : fpOf f = (q : Fp) := by rw [f_post1, q_i64 i_post]; norm_num [q]
    have h3 : fpOf f3 = (d.val : Fp) := by
      rw [f3_post1, show ((i4.val : ℕ) : Fp) = ((i4.val : ℤ) : Fp) by push_cast; rfl, h4]
      push_cast; simp
    rw [r_post1, f2_post1, f1_post1, hf, h3]
/-- round_to_q gives the dither plus the centred residue, mod q. -/
@[step] theorem spread_spec (x : field.Fp) (d : I128) (hx : FpOk x) (hd : |d.val| < 2 ^ 62) :
    lift.round_to_q x d ⦃ y => FqOk y ∧
      fqOf y = ((d.val + (-((q : Fp) * fpOf x) - (d.val : Fp)).valMinAbs : ℤ) : Fq) ⦄ := by
  unfold lift.round_to_q
  step*
  all_goals first
    | (have hd' := abs_lt.1 hd
       have hi := i128_of_i64 i_post
       have he := ZMod.natAbs_valMinAbs_le (fpOf f)
       rw [← e_post] at he
       simp only [Moulin.P] at he
       first
       | (rw [hi]; scalar_tac)
       | (rw [i1_post, hi, q_shift i2_post i3_post]; scalar_tac)
       | (refine ⟨y_post, ?_⟩
          have h5 : (i5.val : ℤ) = d.val + e.val + 8380417 * 2 ^ 40 := by
            rw [i5_post, IScalar.hcast_val_eq, i4_post, i1_post, hi, q_shift i2_post i3_post]; simp; omega
          rw [← f_post1, ← e_post, y_post1,
            show ((i5.val : ℕ) : Fq) = ((i5.val : ℤ) : Fq) by push_cast; rfl, h5]
          push_cast; simp))

@[step] theorem fq_value_spec (a : field.Fq) : field.Fq.value a ⦃ r => r = a ⦄ := by
  unfold field.Fq.value; simp
@[step] theorem reciprocal_spec : lift.RECIPROCAL ⦃ r => r.val = 550293143937 ⦄ := by
  unfold lift.RECIPROCAL
  step*
  all_goals have h1 : i1.val = 8380417 := by rw [i1_post, UScalar.cast_val_eq]; unfold field.Q; simp
  all_goals have h5 : i5.val = 8380417 := by rw [i5_post, UScalar.cast_val_eq]; unfold field.Q; simp
  · rw [i6_post, h5]; norm_num
  · have hi : i.val = 2 ^ 63 := by rw [i_post]; simp [U64.size, U64.numBits]
    rw [r_post, i4_post, i3_post, i2_post, i6_post, hi, h1, h5]; norm_num
/-- phase gives the 14 bits by which a value mod q enters the choice of offsets. -/
@[step] theorem phase_spec (w : field.Fq) (hw : FqOk w) : lift.phase w ⦃ r => r.val = (Steer.ph (fqOf w)).val ⦄ := by
  unfold lift.phase
  step*
  have hw' : w.val < 8380417 := hw
  have h1 : i1.val = w.val := by rw [i1_post, i_post, UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
  have h2 : i2.val = w.val * 2 ^ 15 := by
    rw [i2_post, h1, Nat.shiftLeft_eq]; simp [U64.size, U64.numBits]; omega
  have h3 : i3.val = 8380417 := by rw [i3_post, UScalar.cast_val_eq]; unfold field.Q; simp
  have h4 : i4.val = w.val * 2 ^ 15 + 8380417 := by
    rw [i4_post, UScalar.cast_val_eq, n_post, h2, h3]; simp [UScalarTy.numBits]; omega
  have h6 : i6.val = 550293143937 := by rw [i6_post, UScalar.cast_val_eq, i5_post]; simp [UScalarTy.numBits]
  have h8 : i8.val = (w.val * 2 ^ 15 + 8380417) * 550293143937 / 2 ^ 63 := by
    rw [i8_post, i7_post, h4, h6, Nat.shiftRight_eq_div_pow]
  have h9 : i9.val = (w.val * 2 ^ 15 + 8380417) * 550293143937 / 2 ^ 63 % 2 ^ 16 := by
    rw [i9_post, UScalar.cast_val_eq, h8]; simp [UScalarTy.numBits]
  have hv : (fqOf w).val = w.val := ZMod.val_natCast_of_lt hw
  rw [← Steer.phase_val, hv, UScalar.val_and, h9, show (16383#u16 : U16).val = 2 ^ 14 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
end Refine.Helped
