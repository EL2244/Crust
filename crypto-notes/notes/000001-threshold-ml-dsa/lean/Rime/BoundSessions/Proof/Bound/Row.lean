import Rime.BoundSessions.Proof.Bound.RowKey
import Rime.BoundSessions.Proof.Bound.Statement
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit made_msis two_le_width)
export Common.Hop (Shaped Shaped.comp')
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen
variable (tl : Tools) (ls : Hop.Lasts)
include tl ls
theorem msis {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) : Msis T w C' ld r := by
  have k := two_le_width G
  refine ((Shaped.comp' tl ls (by omega) (leads_dealt tl h r True) (made_msis ls T C' k (fun g a x y l => (h.work g a x y l).1) True)).mono
    (le_of_eq rfl) fun _ d => d.1).solver' tl ls (fun A => by simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]) ?_ (fun _ => k) fun _ _ => rfl
  simp only [max_self]; omega
end Rime.BoundSessions.Bound
