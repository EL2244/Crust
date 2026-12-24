import Common.Projection.Proof.Markov
import Common.Projection.Proof.Figures
/-! # The projection lemma: top theorems -/
namespace Common.Projection

theorem claim : Claim := claimAt_of _ fun M _ hb h4 v y hv => row_le M hb h4 v y hv
theorem figures : Figures := figures_hold
theorem uses : Uses := ⟨use_of claim (by norm_num) figures.1, use_of claim (by norm_num) figures.2⟩
end Common.Projection
