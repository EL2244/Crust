import Ml87.Glaze.Centred.Game.Proof.Keys
import Ml87.Glaze.Joined.Proof.Session.Parts
-- A copy of `Glaze.Joined.Proof.Session.Keys` at the constants of ML-DSA-87.
/-! # The key: good matrices and the rate of the check -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Subgaussian JointTest Classical Function
open Finset hiding image
open scoped ENNReal

theorem keyed_holds : PairsHidden := by
  intro Γ n U fit
  obtain ⟨h0, h1⟩ := (by decide +kernel : ∀ ρ ∈ keys, 0 < ρ.T ∧ ρ.T ≤ ρ.N) _ fit.lines.1
  have rate : (keyed Γ.ρ).toOuterMeasure {d | Passed Γ d} = (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d} :=
    PMF.toOuterMeasure_map_apply ..
  refine ⟨?_, rate ▸ fit.dealer.rate, card_compl_set U h0 h1⟩
  · have some : (keyed Γ.ρ).toOuterMeasure {d | Passed Γ d} ≠ 0 := fun z => by
      have := fit.dealer.rate; rw [← rate, z] at this; simp at this
    have m := goodMatrices
    rw [GoodMatrices, Smoothing.Mostly] at m
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ (m.trans (le_of_eq ?_)))
    · rw [mean_unif_prod]
      refine mean_le _ fun r _ => mean_mono _ fun A _ => mean_le _ fun d hd => ind_mono fun bad even => bad ⟨?_, given_passes some hd, ?_⟩
      · rwa [one_div, ← inv_pow] at even
      · obtain ⟨d', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (support_given_subset hd); rfl
    · rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num), one_div, ENNReal.inv_pow]; simp

end Glaze.Game.Joined
