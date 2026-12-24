import Ml87.Glaze.Joined.Proof.Runs.Drawn
import Ml87.Glaze.Joined.Proof.Runs.Ideal
import Ml87.Glaze.Joined.Proof.Trials.Main
-- A copy of `Glaze.Joined.Proof.Runs.Near` at the constants of ML-DSA-87.
/-! # The honest run over the argument is near the plain experiment with real trials -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
open Joined.Run
open scoped ENNReal

theorem runs₃_of (spread : MaskSpread) : Runs₃ := fun Γ Qa Qs C J last _ lines sound tame fits B hl good => by
  obtain ⟨X, R, D, x₀, free, hop, rare⟩ := exists_ideal spread J
  rw [← lazy_plain₃ R x₀ realTest last sound fits, env₃]
  refine (congrArg (statDist · _) ((Env.law_random laws₃ _).trans ((lazy_congr_fixed laws₃ fun G => play_whole G fits C last).trans (lazy_down _)))).trans_le ?_
  refine (statDist_le_iff (by positivity)).2 (excess_le_of_means fun φ h1 => lazy_le_add _ fun g sup => ?_)
  have one := hop g _ (wholeCode (· ∈ C) J last) (fun r => φ r.1) (fun r => (if D.Bad r.2 then 0 else φ r.1) + ind (D.Bad r.2)) (fun _ => h1 _) fun r r' e => by
    split_ifs with c
    · rw [ind_pos c, zero_add]; exact h1 _
    · rw [e.resolve_left c]; exact le_self_add
  have two := whole_cpl D (bad := (· ∈ C)) lines sound tame fits B hl good free g sup (fun r => if D.Bad r.2 then 0 else φ r.1) φ
    (fun r => by split_ifs; exacts [zero_le, h1 _]) fun r o e => by split_ifs with c; exacts [zero_le, e.resolve_left c ▸ le_rfl]
  rw [one_mul, add_zero] at one two
  rw [Witness.fixed_map, fixed_rigged, mean_map]
  refine one.trans ((mean_add ..).trans_le (add_le_add two ((rare ..).trans_eq ?_)))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
    ENNReal.ofReal_one, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
theorem runs₃ : Runs₃ := runs₃_of maskSpread

end Glaze.Game.Joined
