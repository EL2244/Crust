import Rime.Proof.Lemmas.Laws.GDefs

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG.HermSpec

def Lin : Prop := ∀ j k x, He j x * He k x =
  ∑ i ∈ range (min j k + 1), ((i ! * j.choose i * k.choose i : ℕ) : ℝ) * He (j + k - 2 * i) x
def Wick : Prop := ∀ (k : ℕ) (x : ℝ), ((He k x : ℝ) : ℂ) = ∫ g, ((x : ℂ) + Complex.I * (g : ℝ)) ^ k ∂γ1
def GenC : Prop := ∀ (x : ℝ) (s : ℂ),
  HasSum (fun k => ((He k x : ℝ) : ℂ) * s ^ k / (k ! : ℂ)) (Complex.exp (s * x - s ^ 2 / 2))

def Mehler : Prop := ∀ ρ y τ : ℝ, 0 ≤ ρ → ρ < 1 →
  HasSum (fun k => ρ ^ k * h k y * h k τ) (mehler ρ y τ)

end Mldsa.LawG.HermSpec
