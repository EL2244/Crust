import Rime.Proof.Lemmas.Binding.Mat
import Ml87.Glaze.Rime.Proof.Lemmas.Binding.SmInst
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintDefs
import Rime.Proof.Lemmas.Hints.H3
import Rime.Proof.Lemmas.Hints.RoundH3
import Rime.Proof.Lemmas.Hints.Smooth
import Rime.Proof.Lemmas.Renyi.Resp
-- A copy of `Rime.Proof.Lemmas.Gaussian.HintDefs2`, cut to what is used here, with no constant changed.
/-! # Lemmas on Gaussians over lattices: definitions and statements -/
open Rime.Lemmas.Binding Rime.Lemmas.Hints Rime.Lemmas.Hybrids

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory ProbabilityTheory

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Binding (Ex ind)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF cellLaw mass openW)
open Common (Fq)
open Common.Smoothing (Rq rmul)
open Rime.Lemmas.Hybrids (DG wP cond SR nsq rho Nd)
open Rime.Lemmas.Hints (delta r0 RR N intE)
open Rime.Lemmas.Renyi.Resp (e1 etaPlus gPlus kappa dF psiF)
open Rime.Lemmas.Ring

/-- The map smooths at the deviations s: the Gaussian mass of the dual lattice off zero is at most ε. -/
def Good {ι G : Type} [Fintype ι] [AddCommGroup G] (Ab : (ι → ℤ) →+ G) (s : ι → ℝ) (ε : ℝ) : Prop :=
  eps Ab s ≤ ENNReal.ofReal ε
noncomputable def prA (k l : ℕ) (E : Mat k l → Prop) : ℝ≥0∞ :=
  Ex (PMF.uniformOfFintype (Mat k l)) fun A => ind (E A)

def GoodNum : Prop :=
  prA 8 7 (fun A => ¬ Good (Abar A) (blk 8 7 (√32 * 941) 941) ((2 : ℝ) ^ (-110 : ℤ))) ≤ 2⁻¹ ^ 290 ∧
  ∀ V2 : ℝ, 6 * 10 ^ 7 ≤ V2 →
    prA 8 7 (fun A => ¬ Good (Abar A) (blk 8 7 √(32 * V2 / 2) √(V2 / 2)) ((2 : ℝ) ^ (-400 : ℤ))) ≤ 2⁻¹ ^ 9000

end Rime.Lemmas.GaussianHints
