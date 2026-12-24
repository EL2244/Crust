import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Shared.Mldsa.Renyi

universe u

/-- Histories: the first state, then one message for each step. -/
def Hist (A : Type u) (M : ℕ → Type u) : ℕ → Type u
  | 0 => A
  | n + 1 => Hist A M n × M n

variable {A : Type u} {M : ℕ → Type u} [MeasurableSpace A] [∀ n, MeasurableSpace (M n)]

instance instHist : ∀ n, MeasurableSpace (Hist A M n)
  | 0 => inferInstanceAs (MeasurableSpace A)
  | n + 1 => @Prod.instMeasurableSpace (Hist A M n) (M n) (instHist n) _

/-- The distribution of the history after `n` steps, when step `t` draws its message from `k t` on the past. -/
noncomputable def law (μ : Measure A) (k : ∀ t, Kernel (Hist A M t) (M t)) :
    ∀ n, Measure (Hist A M n)
  | 0 => μ
  | n + 1 => (law μ k n ⊗ₘ k n : Measure (Hist A M n × M n))

theorem finite_law (μ : Measure A) [IsFiniteMeasure μ] (k : ∀ t, Kernel (Hist A M t) (M t))
    [∀ t, IsFiniteKernel (k t)] : ∀ n, IsFiniteMeasure (law μ k n)
  | 0 => ‹_›
  | n + 1 => by
    have := finite_law μ k n
    exact (inferInstance : IsFiniteMeasure (law μ k n ⊗ₘ k n))

end Shared.Mldsa.Renyi
