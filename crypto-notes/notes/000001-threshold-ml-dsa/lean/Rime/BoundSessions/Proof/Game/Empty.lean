import Rime.BoundSessions.Proof.Game.Sessions.Empty
import Rime.BoundSessions.Statement.Claims
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Small

end Rime.BoundSessions.Model.Small
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common

namespace Small
theorem all_idle {G : Setting} {T : Signer G} {ι : Type} (l : List ι) : all (T := T) l (fun _ => pure ()) = pure () := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih
end Small
open Rime.BoundSessions.Model.Small Small

theorem empty : Empty := by
  intro ρ _ hn W r
  have key (p seed i a y) : round (W := W) ⟨r, false⟩ p seed i a y = round ⟨r, true⟩ p seed i a y := by
    cases a <;> cases y <;> try rfl
    unfold round
    simp only [none_empty (G := setting ρ W) hn, show ∀ f, all (T := signer ρ W) ([] : List (Party (setting ρ W))) f = pure () from fun _ => rfl, all_idle]
    rfl
  funext y s
  cases y <;> try rfl
  unfold answer
  simp only [key]
end Rime.BoundSessions.Model
