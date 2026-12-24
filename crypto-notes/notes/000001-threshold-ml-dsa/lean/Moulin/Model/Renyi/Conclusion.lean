import Moulin.Model.Renyi.Adaptive

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad

variable {Ξ : Type} [Fintype Ξ] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

/-- The conclusion of the rejection theorem at the order `a`. The environment makes any number of moves, of which at most
`M` are attempts. The probability of an event in the real process is at most `(s0^N σ^M)^(1/a)` times its simulated
probability to the power `(a - 1)/a`, plus `N eps`, where `N` is the lesser of `M` and the number of blocks. -/
def ConclM [Countable V] (S : Src Ξ ι) (ρ : ℝ) (A : Acts Y V) (a : ℕ) (s0 σ eps : ℝ) : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] (A₀ : Type) [MeasurableSpace A₀] (μ : Measure A₀)
    [IsProbabilityMeasure μ] (ch : ∀ t, Hs A₀ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)),
    Legal ch → ∀ (T M : ℕ), (∀ h, (used ch T h).card ≤ M) →
      ∀ E : Set (Hs A₀ ι T), MeasurableSet E →
      proc S ρ A μ ch hch T E ≤
        ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) ^ (1 / (a : ℝ)) *
            proc S ρ A.sim μ ch hch T E ^ (((a : ℝ) - 1) / a) +
          (min (Fintype.card β) M : ℕ) * ENNReal.ofReal eps

def SpecInterM (Ξ ι J V : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [Countable V] : Prop :=
  ∀ (Y : Layout ι J) (S : Src Ξ ι) (ρ : ℝ) (A : Acts Y V) (a : ℕ) (s0 σ eps : ℝ),
    ρ ^ 2 < 1 → (∀ j b, 0 < A.g j b) → (∀ j b, A.g j b < 1) → (∀ j b x, 0 ≤ A.p j b x) →
    (∀ j b x, A.p j b x ≤ 1) → 2 ≤ a → 1 ≤ s0 → 1 ≤ σ → 0 ≤ eps →
    BlockPot S ρ A a s0 σ eps → ConclM S ρ A a s0 σ eps

end Moulin.Proof.Renyi.Ad
