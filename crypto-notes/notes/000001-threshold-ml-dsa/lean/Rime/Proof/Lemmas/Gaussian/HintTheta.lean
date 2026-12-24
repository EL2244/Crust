import Rime.Proof.Lemmas.Gaussian.HintDefs2
import Rime.Proof.Lemmas.Gaussian.HintThetaN

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory ProbabilityTheory Matrix

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Hints

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem posDef_of_ge {s : ι → ℝ} (hs : ∀ i, 0 < s i) {S : Matrix ι ι ℝ}
    (hS : (S - diagonal fun i => s i ^ 2).PosSemidef) : S.PosDef := by
  have h := (PosDef.diagonal (d := fun i => s i ^ 2) fun i => pow_pos (hs i) 2).add_posSemidef hS
  rwa [add_sub_cancel] at h

end

theorem eps_zero_le {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] (Ab : (ι → ℤ) →+ G) (s : ι → ℝ) :
    eps (0 : (ι → ℤ) →+ Unit) s ≤ eps Ab s :=
  ENNReal.tsum_mono_subtype (fun ξ => ENNReal.ofReal (ghat s ξ))
    (s := {ξ | ξ ∈ dualLat (0 : (ι → ℤ) →+ Unit) ∧ ξ ≠ 0}) (t := {ξ | ξ ∈ dualLat Ab ∧ ξ ≠ 0})
    fun _ h => ⟨fun x _ => h.1 x rfl, h.2⟩

theorem smooth_coset {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] {Ab : (ι → ℤ) →+ G}
    {s : ι → ℝ} {ε : ℝ} {S : Matrix ι ι ℝ} (m : ι → ℝ) (hA : Function.Surjective Ab) (hs : ∀ i, 0 < s i)
    (h0 : 0 ≤ ε) (hg : Good Ab s ε) (hS : (S - diagonal fun i => s i ^ 2).PosSemidef) (w : G) :
    ∑' z : ι → ℤ, (if Ab z = w then ENNReal.ofReal (pdfM S fun i => z i - m i) else 0) ∈
      Set.Icc (ENNReal.ofReal ((1 - ε) / Fintype.card G)) (ENNReal.ofReal ((1 + ε) / Fintype.card G)) := by
  set μ : E ι := WithLp.toLp 2 m
  have h := S1 hA hs h0 hg μ hS (continuous_pdfM_sub S μ) (fun _ => pdfM_nonneg _ _)
    (N_eq_pdf μ (posDef_of_ge hs hS)) w
  convert h using 1
  refine ((tsum_subtype {z : ι → ℤ | Ab z = w}
    (fun z => ENNReal.ofReal (pdfM S (intE z - μ).ofLp))).trans (tsum_congr fun z => ?_)).symm
  by_cases hz : Ab z = w
  · rw [Set.indicator_of_mem (by exact hz), if_pos hz]; rfl
  · rw [Set.indicator_of_notMem (by exact hz), if_neg hz]

theorem smoothA_holds : SmoothA := by
  intro ι G _ _ _ _ Ab s ε S m hA hs h0 hg hS
  refine ⟨smooth_coset m hA hs h0 hg hS, ?_⟩
  have h := smooth_coset (Ab := (0 : (ι → ℤ) →+ Unit)) m (fun _ => ⟨0, rfl⟩) hs h0
    ((eps_zero_le Ab s).trans hg) hS ()
  simpa using h

end Rime.Lemmas.GaussianHints
