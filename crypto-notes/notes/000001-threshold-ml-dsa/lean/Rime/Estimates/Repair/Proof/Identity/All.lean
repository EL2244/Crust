import Rime.Estimates.Repair.Proof.Identity.Closed
namespace Rime.Estimates.Repair.Identity
/-- The claims and the bound with numbers, for all caps on repair. -/
theorem all : ∀ [Caps], Claims ∧ Closed := ⟨claims, closed⟩
end Rime.Estimates.Repair.Identity
