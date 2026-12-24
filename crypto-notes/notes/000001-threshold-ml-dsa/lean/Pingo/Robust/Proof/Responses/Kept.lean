import Pingo.Robust.Statement.Responses
import Pingo.Masks.Main
/-! # Game 5 with at most `2⁸¹` kept pieces -/
noncomputable section
namespace Pingo.Robust.Proof
open Common

theorem kept : Kept := by
  intro Q R X entry E p N total a a2 a12 hN m
  have ha : 1 < a := by linarith
  refine (toReal_apply_le_renyi ha (Real.exp_pos _).le (Masks.Proof.renyi_masked Masks.game5 entry E p a2 a12 m) True).trans ?_
  have e : (N : ℝ) * 2 ^ (-86.9 : ℝ) ≤ 2 ^ (-5.9 : ℝ) :=
    calc (N : ℝ) * 2 ^ (-86.9 : ℝ) ≤ 2 ^ ((81 : ℕ) : ℝ) * 2 ^ (-86.9 : ℝ) := by
          gcongr; rw [Real.rpow_natCast]; exact_mod_cast hN
      _ = 2 ^ (((81 : ℕ) : ℝ) + -86.9) := (Real.rpow_add two_pos ..).symm
      _ = _ := by norm_num
  rw [← Real.exp_mul, mul_one_div, mul_div_cancel_left₀ _ (show a ≠ 0 by linarith)]
  unfold Env.Pr
  gcongr

end Pingo.Robust.Proof
