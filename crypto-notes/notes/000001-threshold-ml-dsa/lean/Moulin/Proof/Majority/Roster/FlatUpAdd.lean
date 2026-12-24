import Moulin.Proof.Majority.Roster.FlatPlanGates
import Moulin.Proof.Majority.Roster.FlatUpBase
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
variable {G : Setup} {gs : Gates G} {r r' : ℕ} {g : Passed G}

theorem Shaped.append {b a} (h : Shaped gs r b a) : Shaped (gs ++ [g]) r b a := by
  obtain ⟨L, st⟩ := a
  cases st <;> first | exact h | exact ⟨h.1, h.2.append⟩
end MoulinUnaided.Whole.Marking
