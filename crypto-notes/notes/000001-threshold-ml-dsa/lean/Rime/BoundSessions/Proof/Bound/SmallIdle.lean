import Rime.BoundSessions.Proof.Bound.SmallIdleKey
import Rime.BoundSessions.Witness.Live.KeyEval
import Rime.Proof.Bound.SmallIdle
namespace Rime.BoundSessions.Bound
export Rime.Bound (Within)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Bound.Idle
export Rime.Bound.Idle (None Only unit_mass)
end Rime.BoundSessions.Bound.Idle
noncomputable section
namespace Rime.BoundSessions.Bound
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen
namespace Idle
def still {G : Setting} {T : Signer G} (f : Forgery G) : Foe T := ⟨{ X := Unit, V := Unit, W := Unit, K := 1 }, fun _ => 1, fun _ => .ret f⟩
theorem keeps {G : Setting} {T : Signer G} (f : Forgery G) : Keeps (still (T := T) f) (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) :=
  ⟨by norm_num [Within], ⟨unit_mass,
    fun _ => trivial⟩, fun _ => trivial⟩
end Idle
end Rime.BoundSessions.Bound
