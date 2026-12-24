import MoulinTracked.Proof.Signs.PDefs
import Moulin.Proof.Rejection.InterA
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace MoulinTracked.Proof.Closing
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs Moulin.Proof.Outcomes Moulin.Proof.Outcomes.Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V D : Type} [Countable V] [Fintype D] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]
variable {Ξ : Type} [Fintype Ξ] {𝔄 : Type} [Fintype 𝔄] [MeasurableSpace 𝔄]

noncomputable def procF (S : β → Src Ξ ι) (ρ : ℝ) (A : β → ActsD Y V D) (μ : Measure A₀)
    (ch : ∀ t, HsD A₀ D ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (T : ℕ) : Measure (HsD A₀ D ι T) :=
  ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, (S B).w (ξ B)) •
    Shared.Mldsa.Renyi.law μ (fun t => stepK (respondB ρ A fun B => (S B).x (ξ B)) (ch t) (hch t)) T

noncomputable def procP (W : PSrc 𝔄 Ξ ι) (ρ : ℝ) (A : β → ActsD Y V D) (μ : Measure A₀)
    (ch : ∀ t, HsD (A₀ × (β → 𝔄)) D ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (T : ℕ) :
    Measure (HsD (A₀ × (β → 𝔄)) D ι T) :=
  ∑ Av : β → 𝔄, ENNReal.ofReal (∏ B, W.u (Av B)) •
    procF (fun B => W.S (Av B)) ρ A (μ.map fun a => (a, Av)) ch hch T

def Concl (W : PSrc 𝔄 Ξ ι) (ρ : ℝ) (A : β → ActsD Y V D) (a : ℕ) (s0 σ eps : ℝ) : Prop :=
  ∀ (A₀ : Type) [MeasurableSpace A₀] (μ : Measure A₀) [IsProbabilityMeasure μ]
    (ch : ∀ t, HsD (A₀ × (β → 𝔄)) D ι t → Move β J V) (hch : ∀ t, Measurable (ch t)),
    LegalD ch → ∀ (T M : ℕ), (∀ h, (usedD ch T h).card ≤ M) →
      ∀ E : Set (HsD (A₀ × (β → 𝔄)) D ι T), MeasurableSet E →
      procP W ρ A μ ch hch T E ≤
        ENNReal.ofReal (s0 ^ Fintype.card β * σ ^ M) ^ (1 / (a : ℝ)) *
            procP W ρ (fun B => (A B).sim) μ ch hch T E ^ (((a : ℝ) - 1) / a) +
          (Fintype.card β : ℝ≥0∞) * ENNReal.ofReal eps

def BlockAvg (W : PSrc 𝔄 Ξ ι) (ρ Smax cap : ℝ) (A : ActsD Y V D) (a : ℕ) (s0 σ eps : ℝ) : Prop :=
  ∃ s0' eps' : 𝔄 → ℝ, (∀ x, 1 ≤ s0' x) ∧ (∀ x, 0 ≤ eps' x) ∧
    (∀ x, BlockPotD (W.S x) ρ Smax cap A a (s0' x) σ (eps' x)) ∧
    ∑ x, W.u x * s0' x ≤ s0 ∧ ∑ x, W.u x * eps' x ≤ eps

end MoulinTracked.Proof.Closing
