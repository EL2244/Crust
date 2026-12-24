import Moulin.Model.Nonce
import Moulin.Model.Renyi.Adaptive
open Moulin.Proof.Nonce
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
namespace Moulin.Proof.Family
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}
  {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀] {Ξ : Type} [Fintype Ξ]
noncomputable def respond (ρ : ℝ) (A : β → Acts Y V) (x : β → ι → ℝ) (m : Move β J V) : Measure (Obs ι) :=
  match (m : Option (β × J × V)) with
  | none => Measure.dirac (false, 0)
  | some m => stepM ρ (A m.1) m.2.1 m.2.2 (x m.1)
noncomputable def proc [Countable V] (S : Src Ξ ι) (ρ : ℝ) (A : β → Acts Y V) (μ : Measure A₀)
    (ch : ∀ t, Hs A₀ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (T : ℕ) : Measure (Hs A₀ ι T) :=
  ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) •
    Shared.Mldsa.Renyi.law μ (fun t => stepK (respond ρ A fun B => S.x (ξ B)) (ch t) (hch t)) T
def Concl [Countable V] (S : Src Ξ ι) (ρ : ℝ) (A : β → Acts Y V) (a : ℕ) (s0 σ eps : ℝ) : Prop :=
  ∀ (A₀ : Type) [MeasurableSpace A₀] (μ : Measure A₀)
    [IsProbabilityMeasure μ] (ch : ∀ t, Hs A₀ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)),
    Legal ch → ∀ (T M : ℕ), (∀ h, (used ch T h).card ≤ M) →
      ∀ E : Set (Hs A₀ ι T), MeasurableSet E →
      proc S ρ A μ ch hch T E ≤
        ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) ^ (1 / (a : ℝ)) *
            proc S ρ (fun B => (A B).sim) μ ch hch T E ^ (((a : ℝ) - 1) / a) +
          (min (Fintype.card β) M : ℕ) * ENNReal.ofReal eps
def Holds (s0 σ eps : ℝ) : Prop :=
  ∀ (ι J V β : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Countable V] [Fintype β] [DecidableEq β]
    (Y : Layout ι J) (U : Matrix ι ι ℝ) (A : β → Acts Y V) (bb Smax cap ρ0 : β → ℝ),
    Fintype.card ι = 11264 → Flat U → Fintype.card J ≤ 4 → (∀ B, 0 < bb B ∧ 30 * bb B ^ 2 * (161 / 160) ≤ 297 / 2500 ∧
      8999995 / 1000000 * bb B ≤ Smax B ∧ 167996 / 10000 * bb B ≤ cap B ∧ 0 ≤ ρ0 B ∧ ρ0 B ≤ 1 / 2 ^ 41 ∧
      Gate rho (bb B) (Smax B) (cap B) (369 / 500) (989 / 1000) (ρ0 B) (A B)) →
    Concl (srcG law rho U) rho A 512 s0 σ eps
end Moulin.Proof.Family
