import Refine.Graupel.Statement.Unforgeable
import Refine.Graupel.Proof.Game
import Graupel.Main
/-! # The model's bound, on the crate's calls -/
noncomputable section
namespace Refine.Graupel
open Common Common.Threshold _root_.Graupel Finset MeasureTheory

theorem unforgeable_of (h : Carried) : Unforgeable := by
  intro D moment C ε A qH M hC hε hE hA
  obtain ⟨h1, h2, h3, h4, h5⟩ := h D moment C A
  have : IsProbabilityMeasure tables := by unfold tables; infer_instance
  refine ⟨_, ?_, h1, h3.le.trans ?_⟩
  · refine Integrable.of_bound h2.aestronglyMeasurable 1 (.of_forall fun O => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (by norm_num) (Env.pr_nonneg _ _), Env.pr_le_one _ _⟩
  · have hB : Bounded D.F D.T D.N (D.relay A) qH M := fun x =>
      ⟨(h4 qH (fun v => (hA v).1) x).law, (h5 M (fun v => (hA v).2) x).law⟩
    cases moment
    · exact _root_.Graupel.unforgeable D.E D.F D.T D.N C ε _ qH M D.sizes.2.1 D.sizes.2.2 hC hε hE hB
    · exact _root_.Graupel.unforgeable_at_last_message D.E D.F D.T D.N C ε _ qH M D.sizes.2.1 D.sizes.2.2 hC hε hE hB
end Refine.Graupel
