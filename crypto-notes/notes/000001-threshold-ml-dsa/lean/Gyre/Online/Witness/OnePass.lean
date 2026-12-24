import Gyre.Online.Proof.RateAsks
import Gyre.Online.Proof.RateGap
import Common.LowBits.Mean.Witness
/-! # A signer with one pass is atypical under every hash -/
noncomputable section
namespace Gyre.Online.Witness
open Classical Common Common.Regularity Common.LowBits Common.LowBits.Mean
open scoped ENNReal

/-- Control for the lower bound on the loop in Common.LowBits.Mean: with one pass, each key has an irregular matrix or a signer
that gives up on most messages. -/
theorem one_pass (pre : Bytes) (H : Bytes → Out) : ENNReal.ofReal (share pre 1 H) = 1 := by
  have bad (a : Rho × Mat) (k) (hk : k ∈ Stock.key.support) : oneIf (Bad pre 1 H a k) = 1 := by
    refine if_pos (or_iff_not_imp_right.2 fun n => ?_)
    have hf : fine a.2 ≤ 1 / 2 ^ 27 := by
      rw [le_div_iff₀ (by positivity)]; push_cast at n; linarith
    have low : ENNReal.ofReal (3 / 4) ≤ .ofReal (failAt H pre 1 a k) := by
      rw [failAt, ← mean_oneIf, probeLaw, LowBits.mean_bind, ← LowBits.mean_const (message pre) (.ofReal (3 / 4))]
      refine LowBits.mean_mono fun m => ?_
      have g := abs_le.1 (gapHolds H a.2 k (LowBits.muOf H a k m) (Stock.key_short hk))
      have s := (simRate_le (H := H) (t := image a.2 k) (mu := LowBits.muOf H a k m)).trans normRate_le
      have e : signLaw H 1 a k m = pass H a.2 k (LowBits.muOf H a k m) := by
        rw [signLaw_eq, loop, show (fun x : Option Sig => x.elim (loop _ 0) fun a => PMF.pure (some a)) = PMF.pure from
          funext fun x => by cases x <;> rfl, PMF.bind_pure]
        exact (Common.Env.law_fixed _ _).symm
      rw [LowBits.mean_map, e]
      refine le_trans ?_ (ENNReal.le_tsum none)
      beta_reduce
      rw [oneIf, if_pos (by simp), mul_one]
      refine ENNReal.ofReal_le_of_le_toReal ?_
      unfold signRate at g
      have : (1 : ℝ) / 2 ^ 27 ≤ 1 / 100 := by norm_num
      linarith
    have := (ENNReal.ofReal_le_ofReal_iff (chance_nonneg _ _)).1 low
    unfold failAt; linarith
  rw [share_mean]
  refine le_antisymm (LowBits.mean_le fun _ _ => LowBits.mean_le fun _ _ => LowBits.mean_le fun _ _ => oneIf_le_one _) ?_
  rw [← LowBits.mean_const (unif Rho) 1]
  refine LowBits.mean_mono fun rho => ?_
  rw [← LowBits.mean_const (unif Mat) 1]
  refine LowBits.mean_mono fun A => ?_
  rw [← LowBits.mean_const Stock.key 1]
  exact LowBits.mean_mono_on fun k hk => (bad _ k hk).ge
end Gyre.Online.Witness
