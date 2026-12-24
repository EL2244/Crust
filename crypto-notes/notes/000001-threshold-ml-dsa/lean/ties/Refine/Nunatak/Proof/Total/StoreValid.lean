import Refine.Nunatak.Proof.Party.Plan
import Refine.Nunatak.Statement.Total
import Refine.Nunatak.Proof.Dealer.FormsValid
/-! # The crate takes each plan that PlanOk names -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire

theorem valid_of_planOk {plan : nunatak.engine.Plan} (h : PlanOk plan) : nunatak.engine.Plan.valid plan = ok true := by
  obtain ⟨r, e, q⟩ := WP.spec_imp_exists (Engine.plan_takes plan)
  rw [e, q.2 h]

end Refine.Nunatak
