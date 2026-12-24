import Gyre.Band.Proof.Stops
/-! # A control on the irregularity: the zero matrix is far from regular -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online (View Short cOf law_map law_bind law_sample law_pure challengeOf_fixed)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- At the zero matrix and `D = 0`, the high bits are always zero. -/
theorem rounded_zero (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16)) : Online.rounded 0 (Online.scaled 0 xi 0 u) u = 0 := by
  funext k
  have hu := ZMod.val_lt (u k)
  have o : Online.offset 0 = -1 := by unfold Online.offset; simp [q]
  have x : Online.scaled 0 xi 0 u k - ((-1 : ℤ) : Fq) = ((4190081 + (u k).val : ℕ) : Fq) := by
    have : Mat.app 0 (fun i => (((xi i).val / 8 : ℕ) : Fq) - 523776) k = 0 := congrFun (zero_app _) k
    unfold Online.scaled
    rw [this]
    push_cast
    simp only [Pi.zero_apply]
    ring
  unfold Online.rounded Online.lift
  rw [Pi.zero_apply, o, x, ZMod.val_cast_of_lt (by unfold q; omega)]
  push_cast
  rw [ZMod.natCast_zmod_val, Pi.zero_apply, show (4190081 : ZMod 16) = 1 by decide]
  ring

/-- The irregularity is not small for every matrix. -/
theorem irregular_zero : 1 / 2 < irregular 0 := by
  have hs : Short 0 := by simp [Short, size_zero]
  have d := (event_le_add_statDist _ _ {b | b.1.1 = 0}).trans
    (add_le_add le_rfl (statDist_le_irregular (fun _ _ => 0) 0 0 0 [] hs))
  have real : (law ((fun r => (r.1.1, r.1.2.1)) <$> attempt (fixedHash fun _ _ => 0) 0 0 0 [])).toOuterMeasure
      {b | b.1.1 = 0} = 1 := by
    rw [← mean_ind, law_map, mean_map, mean_attempt]
    refine (mean_congr _ fun m _ => ?_).trans (mean_const _ 1)
    unfold Online.view
    simp only [law_bind, law_sample, mean_bind, challengeOf_fixed, law_pure, mean_pure]
    refine (mean_congr _ fun xi _ => (mean_congr _ fun u _ => ind_pos ?_).trans (mean_const _ 1)).trans (mean_const _ 1)
    exact rounded_zero xi u
  have flat' : (law ((fun x => (x.1, x.2.1)) <$> flat (fixedHash fun _ _ => 0) (image 0 0) 0 [])).toOuterMeasure
      {b | b.1.1 = 0} ≤ 4⁻¹ := by
    rw [← mean_ind, law_map, mean_map, law_flat, mean_bind]
    refine mean_le _ fun m _ => ?_
    rw [mean_map]
    refine ((mean_unif_prod fun v : View => ind (v.1 = 0)).trans ?_).trans_le
      (show unif (Vec 6 (ZMod 16)) 0 ≤ 4⁻¹ from ?_)
    · simp only [mean_const, mean_ind_eq]
    · rw [unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      refine ENNReal.inv_le_inv.2 ?_
      exact_mod_cast (show 4 ≤ 16 by norm_num).trans (Nat.le_self_pow (by norm_num) 16)
  have f := ENNReal.toReal_mono (by simp) flat'
  rw [real, ENNReal.toReal_one] at d
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at f
  linarith
end Gyre.Band
