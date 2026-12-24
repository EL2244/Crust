import Refine.MoulinCore.Proof.Field.Lift
/-! # The lift on dithers up to 2^62, the bound included -/
noncomputable section
namespace Refine.Moulin
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core
theorem residue_le (x : field.Fp) (d : I128) (hx : FpOk x) (hd : |d.val| ≤ 2 ^ 62) :
    lift.residue x d ⦃ r => FpOk r ∧ fpOf r = -((Common.q : Moulin.Fp) * fpOf x) - (d.val : Moulin.Fp) ⦄ := by
  unfold lift.residue lift.P
  step*
  · rw [p_shift x_post i2_post]; have := abs_le.1 hd; scalar_tac
  · rw [p_shift x_post i2_post]; have := abs_le.1 hd; scalar_tac
  · refine ⟨r_post, ?_⟩
    have h2 := p_shift x_post i2_post
    have h4 : (i4.val : ℤ) = d.val + 16476570255361 * 2 ^ 19 := by
      have := abs_le.1 hd
      rw [i4_post, IScalar.hcast_val_eq, i3_post, h2]; simp; omega
    have hf : fpOf f = (Common.q : Moulin.Fp) := by rw [f_post1, q_i64 i_post]; norm_num [Common.q]
    have h3 : fpOf f3 = (d.val : Moulin.Fp) := by
      rw [f3_post1, show ((i4.val : ℕ) : Moulin.Fp) = ((i4.val : ℤ) : Moulin.Fp) by push_cast; rfl, h4]
      push_cast; simp
    rw [r_post1, f2_post1, f1_post1, hf, h3]
theorem spread_le (x : field.Fp) (d : I128) (hx : FpOk x) (hd : |d.val| ≤ 2 ^ 62) :
    lift.round_to_q x d ⦃ y => FqOk y ∧
      fqOf y = ((d.val + (-((Common.q : Moulin.Fp) * fpOf x) - (d.val : Moulin.Fp)).valMinAbs : ℤ) : Common.Fq) ⦄ := by
  unfold lift.round_to_q
  refine spec_bind (residue_le x d hx hd) fun f ⟨f_post, f_post1⟩ => ?_
  step*
  all_goals first
    | (have hd' := abs_le.1 hd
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
            show ((i5.val : ℕ) : Common.Fq) = ((i5.val : ℤ) : Common.Fq) by push_cast; rfl, h5]
          push_cast; simp))

end Refine.Moulin
