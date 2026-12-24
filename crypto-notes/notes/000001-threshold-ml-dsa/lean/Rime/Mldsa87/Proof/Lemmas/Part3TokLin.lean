import Rime.Proof.Lemmas.Binding.MatHint
import Rime.Proof.Lemmas.Gaussian.HintRing

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Tokens
open Rime.Lemmas.Binding Rime.Lemmas.Hints Rime.Lemmas.Hints.H3
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)

variable {ι Cl U1 Kt D1 𝒜 G : Type} [Fintype ι] [DecidableEq ι] [Fintype Cl] [DecidableEq Cl] [Fintype Kt]
  [DecidableEq Kt] [Fintype U1] [Nonempty U1] [MeasurableSpace 𝒜] [Countable 𝒜] [MeasurableSingletonClass 𝒜]
  [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

structure Wd (ι : Type) where
  sR : ι → ℝ
  sS : ι → ℝ
  sP : ι → ℝ
  sf : ι → ℝ
  sh : ι → ℝ
  a : ι → ℝ
  sR_pos : ∀ i, 0 < sR i
  sS_pos : ∀ i, 0 < sS i
  sP_pos : ∀ i, 0 < sP i
  sf_gt : ∀ i, 3 < sf i
  sh_pos : ∀ i, 0 < sh i
  a_pos : ∀ i, 0 < a i
  split : ∀ i, sR i ^ 2 = sS i ^ 2 + sP i ^ 2
  post : ∀ i, 1 / a i ^ 2 = 1 / sS i ^ 2 + 1 / sh i ^ 2
  room : ∀ i, 4 ≤ sS i ^ 2 - a i ^ 2
  conv : ∀ i, 2 ≤ sS i * sP i / sR i

theorem Wd.sf_pos (w : Wd ι) (i : ι) : 0 < w.sf i := by linarith [w.sf_gt i]

noncomputable def resid2 (w : Wd ι) (mul : U1 → Cl → Matrix ι ι ℤ) (u : Kt → U1) : Matrix (Kt × ι) (Kt × ι) ℝ :=
  (diagonal fun p : Kt × ι => w.sf p.2 ^ 2 - 9) - Cmat mul u * (diagonal fun q : Cl × ι => w.sh q.2 ^ 2) * (Cmat mul u)ᵀ

noncomputable def hintK2 (w : Wd ι) (mul : U1 → Cl → Matrix ι ι ℤ) (u : Kt → U1) :
    Kernel (E (Cl × ι)) (Kt × ι → ℤ) := RR 3 ∘ₖ linK (Cmat mul u) (resid2 w mul u)

instance (w : Wd ι) (mul : U1 → Cl → Matrix ι ι ℤ) (u : Kt → U1) : IsMarkovKernel (hintK2 w mul u) := by
  have := isMarkovKernel_RR (ι := Kt × ι) (show (0 : ℝ) < 3 by norm_num)
  unfold hintK2; infer_instance

noncomputable def hkL (w : Wd ι) (mul : U1 → Cl → Matrix ι ι ℤ) (H : Cl → E ι) (R' : Cl → ι → ℤ) (u : Kt → U1) :
    PMF (Kt → ι → ℤ) :=
  ((hintK2 w mul u) (flat fun i => H i + toE (R' i))).toPMF.map fun z a i => z (a, i)

end Rime.Lemmas.Tokens
