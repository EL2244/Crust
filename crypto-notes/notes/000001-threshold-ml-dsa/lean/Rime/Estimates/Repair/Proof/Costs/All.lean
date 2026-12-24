import Rime.Estimates.Repair.Proof.Costs.AskTop
import Rime.Estimates.Repair.Proof.Costs.One
import Rime.Estimates.Repair.Proof.Costs.Top
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
theorem all : Claims ∧ Asked ∧ OneClaims := ⟨claims, asks, oneClaims⟩
end Rime.Estimates.Repair.Costs
