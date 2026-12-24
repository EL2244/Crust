import Rime.BoundSessions.Proof.HashBytes.Spec
import Rime.Proof.End.Faces.Spec
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (OnRow)
export Common.Hop (Solver)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Whole
export Rime.Whole (weight)
end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Bound
variable {G : Setting} {T : Signer G}
def Past (C : Coding T) (whole : Bool) (k n : ℕ) : OnRow (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  fun X o' F data fits => Solver ((toTyped C whole).comp X) Ask.isOra o' (fun A => F ((toTyped C whole).run A))
    (fun s => ((), data s.2)) (fits ·.2) (weight whole k) (2 * n) False
end Rime.BoundSessions.Whole
