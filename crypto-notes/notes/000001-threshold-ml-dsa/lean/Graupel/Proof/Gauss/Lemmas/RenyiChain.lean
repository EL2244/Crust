import Graupel.Statement.RejectionAbstract
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Mldsa.Renyi

universe u

variable {A : Type u} {M : ℕ → Type u} [MeasurableSpace A] [∀ n, MeasurableSpace (M n)]

theorem finite_law (μ : Measure A) [IsFiniteMeasure μ] (k : ∀ t, Kernel (History A M t) (M t))
    [∀ t, IsFiniteKernel (k t)] : ∀ n, IsFiniteMeasure (run μ k n)
  | 0 => ‹_›
  | n + 1 => by
    have := finite_law μ k n
    exact (inferInstance : IsFiniteMeasure (run μ k n ⊗ₘ k n))

end Mldsa.Renyi
