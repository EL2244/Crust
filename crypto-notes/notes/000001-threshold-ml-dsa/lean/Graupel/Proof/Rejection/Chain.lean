import Graupel.Statement.RejectionAbstract

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Mldsa.LawG

variable {A M : Type} [MeasurableSpace A] [MeasurableSpace M]

variable {V : Type} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

lemma stepK_finite (m : V → Measure M) (hm : ∀ v, m v Set.univ ≤ 1) {H : Type} [MeasurableSpace H]
    (ch : H → V) (hch : Measurable ch) : IsFiniteKernel (Graupel.Rejection.Abstract.step m ch hch) :=
  ⟨⟨1, ENNReal.one_lt_top, fun x => hm (ch x)⟩⟩

end Mldsa.LawG
