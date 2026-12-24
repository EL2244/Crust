import Ml87.Glaze.Common.Tools.GaussTheta
import Ml87.Glaze.Rime.Model.Functions
import Common.Hops.Game
import Ml87.Common.MLDSA
import Ml87.Glaze.Rime.Proof.Figures.Defs
import Rime.Proof.Lemmas.CommitReveal.GESib
import Ml87.Glaze.Rime.Proof.Figures.SampLaw
import Ml87.Glaze.Rime.Proof.Lemmas.Sampler.Hop
import Rime.Proof.Lemmas.Sampler.Mask
import Shared.Join.Count.Map
import Rime.Proof.Lemmas.Sampler.SMain
import Ml87.Glaze.Shared.Games.Base.MeanRime
-- A copy of `Rime.Proof.Figures.Samp`, cut to what is used here, with no constant changed.
open Common Shared
noncomputable section
namespace Rime.Constants
open Classical Finset Function Shared.GamesRime Rime.Lemmas.Sampler Real
open scoped ENNReal

theorem gauss_DV {num den : ℕ} (h : 0 < (num : ℝ) / den) (y : ℤ) : gauss √(num / den) 0 y = .ofReal (DV num den y) := by
  rw [Gauss.gauss_apply (sqrt_pos.2 h).ne']
  simp only [DV, Gauss.rho, Gauss.theta, sub_zero, sq_sqrt h.le]

end Rime.Constants
