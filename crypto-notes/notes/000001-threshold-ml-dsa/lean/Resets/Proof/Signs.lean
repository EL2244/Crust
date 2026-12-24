import Resets.Statement
import Common.Tools.Verify
/-! # The key part signs -/
noncomputable section
namespace Resets
open Common

theorem signs_holds : Signs := by
  intro H a s msg y ω hs k σ hz hw
  let o := H σ.ct
  have gap : k.A.app y - (k.A.app σ.z - scale (sampleInBall o) (scaleUp k.t1)) =
      scale (sampleInBall o) (modq (s.2 - low (image a.2 s))) := by
    have e : scaleUp (high (image a.2 s)) = a.2.app (modq s.1) + modq s.2 - modq (low (image a.2 s)) :=
      eq_sub_of_add_eq (scaleUp_high_add_low _)
    change a.2.app y - (a.2.app (y + scale (sampleInBall o) (modq s.1)) -
      scale (sampleInBall o) (scaleUp (high (image a.2 s)))) = _
    rw [e, app_add, app_scale, modq_sub, scale_sub, scale_add, scale_sub]; abel
  have near : size (centred (k.A.app y - (k.A.app σ.z - scale (sampleInBall o) (scaleUp k.t1)))) < 261888 := by
    rw [gap]
    refine lt_of_le_of_lt (size_scale_challenge o (η := 5344) ((size_centred_modq _).trans
      ((size_sub_le _ _).trans (Nat.add_le_add hs (size_low_le _))))) (by norm_num)
  have w1 : w1At k σ o = highBits (k.A.app y) := w1At_of_close near
  unfold accepts
  rw [verify_fixed]
  refine congrArg Prog.ret (eq_true ?_)
  exact ⟨⟨hz, by rw [w1]; rfl⟩, hw⟩
end Resets
