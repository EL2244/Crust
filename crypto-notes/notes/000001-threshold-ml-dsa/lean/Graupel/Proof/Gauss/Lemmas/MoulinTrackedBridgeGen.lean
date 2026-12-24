import Graupel.Statement.RejectionAbstract
import Shared.Gauss.Lemmas.WhiteoutGDefsGraupel
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Mldsa.MoulinTracked.Gen

variable {A M X C A0 : Type}

def first : ∀ t, History A (fun _ => M) t → A
  | 0, a => a
  | t + 1, h => first t h.1

def coin (n : ℕ) (c0 : C) (t : ℕ) (a : A0 × (Fin n → C)) : C := if h : t < n then a.2 ⟨t, h⟩ else c0

def replay (n : ℕ) (c0 : C) (x0 : A0 → X) (f : X → C → M → X) :
    ∀ t, History (A0 × (Fin n → C)) (fun _ => M) t → X
  | 0, a => x0 a.1
  | t + 1, h => f (replay n c0 x0 f t h.1) (coin n c0 t (first t h.1)) h.2

def GenLaw : Prop :=
  ∀ (X C M A0 : Type) [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace C]
    [MeasurableSpace M] [MeasurableSpace A0]
    (μ0 : Measure A0) [IsProbabilityMeasure μ0] (ν : Measure C) [IsProbabilityMeasure ν]
    (Rk : Kernel X M) [IsMarkovKernel Rk] (x0 : A0 → X) (f : X → C → M → X) (n : ℕ) (c0 : C)
    (init : PMF X) (Q : X → PMF X),
    Measurable x0 → μ0.map x0 = init.toMeasure →
    (∀ x, Measurable fun p : C × M => f x p.1 p.2) →
    (∀ x, (Set.range fun p : C × M => f x p.1 p.2).Countable) →
    (∀ x, (ν.prod (Rk x)).map (fun p => f x p.1 p.2) = (Q x).toMeasure) →
    ∀ (hrep : ∀ t, Measurable (replay n c0 x0 f t)),
    (∀ t, (Set.range (replay n c0 x0 f t)).Countable) →
    ∀ t ≤ n, (run (μ0.prod (Measure.pi fun _ : Fin n => ν))
        (fun t => Rk.comap (replay n c0 x0 f t) (hrep t)) t).map (replay n c0 x0 f t) =
      (Shared.MldsaGraupel.WhiteoutG.run Q init t).toMeasure

end Mldsa.MoulinTracked.Gen
