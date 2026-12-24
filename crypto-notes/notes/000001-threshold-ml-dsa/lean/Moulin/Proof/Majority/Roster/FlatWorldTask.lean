import Moulin.Proof.Majority.Roster.FlatPlanWorld
noncomputable section
namespace Moulin.Engine.Maj.Sides
open Classical Finset Function
variable {G : Setup} (t : Task G) (n : ℕ)

@[simp] theorem renum_to : (renum t n).to = t.to := by rcases t with ⟨_ | _ | _⟩ <;> rfl
end Moulin.Engine.Maj.Sides
