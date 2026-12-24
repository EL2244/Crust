import Refine.SeedEngineFirm.Witness.Plans.Audit
import Refine.SeedEngineFirm.Witness.Plans.Checks
/-! # Built plans -/
namespace Refine.SeedEngineFirm.Proof
open Met Plans
theorem plansMet : PlansMet :=
  ⟨⟨_, finished, packed⟩, ⟨_, finishedB, levelled⟩, _, _, grew, checked.1, ⟨_, checked.2⟩, grewQ, audits.1, audits.2.1, audits.2.2, drafted⟩
theorem checksMet : ChecksMet := checks
end Refine.SeedEngineFirm.Proof
