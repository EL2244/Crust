import Refine.GraupelReshare.Statement.Unforgeable
import Graupel.Reshare.Main
/-! # The model's bounds, on the crates' calls -/
noncomputable section
namespace Refine.GraupelReshare
open Common Common.Threshold _root_.Graupel Graupel.Reshare MeasureTheory

theorem unforgeable_of (h : Carried) : Unforgeable := by
  intro D moment C ε A qH M hC hε hE hA
  obtain ⟨h1, h2, h3, h4, h5⟩ := h D moment C A
  have : IsProbabilityMeasure tables := by unfold tables; infer_instance
  have calls := fun x => And.intro (h4 qH (fun v => (hA v).1) x).law (h5 M (fun v => (hA v).2) x).law
  refine ⟨_, ?_, h1, h3.le.trans ?_⟩
  · refine Integrable.of_bound h2.aestronglyMeasurable 1 (.of_forall fun O => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (by norm_num) (Env.pr_nonneg _ _), Env.pr_le_one _ _⟩
  · cases moment
    · exact Reshare.unforgeable D.E D.L D.M.kem D.F C ε _ qH M hC hε hE calls
    · exact Reshare.unforgeable_at_last_message D.E D.L D.M.kem D.F C ε _ qH M hC hε hE calls
attribute [local irreducible] Keeps Deployment.relay in
theorem fromCcaAndLattices_of (h : Carried) : FromCcaAndLattices := by
  intro D moment C ε ρ cap A qH M hC hε hE hA B hk
  obtain ⟨h1, h2, h3, h4, h5⟩ := h D moment C A
  have : IsProbabilityMeasure tables := by unfold tables; infer_instance
  have calls := fun x => And.intro (h4 qH (fun v => (hA v).1) x).law (h5 M (fun v => (hA v).2) x).law
  refine ⟨_, ?_, h1, h3.le.trans
    (Reshare.from_cca_and_lattices moment D.E D.L D.M.kem D.F C ε ρ cap (D.relay A) qH M hC hε hE calls hk)⟩
  refine Integrable.of_bound h2.aestronglyMeasurable 1 (.of_forall fun O => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_trans (by norm_num) (Env.pr_nonneg _ _), Env.pr_le_one _ _⟩
end Refine.GraupelReshare
