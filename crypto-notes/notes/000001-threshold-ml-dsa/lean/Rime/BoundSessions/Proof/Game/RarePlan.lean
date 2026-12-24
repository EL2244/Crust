import Rime.BoundSessions.Proof.Game.Base.RarePlan
import Rime.BoundSessions.Statement.Claims
import Rime.Proof.Game.RarePlan
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (calls work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting Until)
end Rime.BoundSessions.Model
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen
export Rime.Model (Until)
def Marked : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Faces fun Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W) => ∃ watch rare, Φ.Marks watch rare
def Work : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, let w := work (setting ρ W) (Share.work ρ)
  Law.Calls (fun _ => true) (setup (W := W)) w ∧ (∀ x y s, Law.Calls (fun _ => true) (answer (W := W) x y s) w) ∧
  ∀ k least weak f s, Law.Calls (fun _ => true) (final (W := W) k least weak f s) w
def Alike : Prop := ∀ (ρ : Row) (W : World ρ.n) e y s, Until Zero (answer (W := W) ⟨false, e⟩ y s) (answer ⟨true, e⟩ y s)
end Rime.BoundSessions.Model
