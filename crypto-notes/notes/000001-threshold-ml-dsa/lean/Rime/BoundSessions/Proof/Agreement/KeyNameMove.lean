import Rime.BoundSessions.Proof.Agreement.KeyCountGame
import Rime.BoundSessions.Proof.Agreement.KeyNameAct
import Rime.BoundSessions.Proof.KeyGeneration.CountBox
import Rime.BoundSessions.Proof.KeyGeneration.NameMove
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' via_call)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (base)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.NP
export Rime.BoundSessions.Keygen.NP (Route)
end Rime.BoundSessions.Agreement.Keygen.NP
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {Q Q' α β γ σ Z Z' : Type} {V : Z → Type}
variable {s : Box' T}
theorem ending_calls (c : Event) {o : Z → Bool} {r : Route T V} (_ : ∀ y, Law.Calls o (r (.inl (.f y))) 0) (a) (n : ℕ) :
    Law.Calls o ((ending T c a s).via r) n := by
  unfold ending; split; · trivial
  split; · trivial
  split
  · trivial
  · trivial
end Rime.BoundSessions.Agreement.Keygen.NP
