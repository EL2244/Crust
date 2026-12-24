import Rime.BoundSessions.Proof.KeyGeneration.Plan
import Rime.Proof.KeyGeneration.EndTwin
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Twin TwinO calls twinO_lift twinO_mk)
end Rime.BoundSessions.Keygen
noncomputable section
namespace Rime.BoundSessions.Keygen
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {Z Z' α β γ δ ι : Type} {V : Z → Type}
variable {Rl' : γ → δ → Prop} {p : Prog Z V α}

variable {G : Setting} {T : Signer G} {k : Ora T ⊕ Cell G → Bool}
theorem twinO_must {b : Prop} {f : Unit → Act T γ} {f' : Unit → Act T δ} (h' : b → TwinO k Rl' (f ()) (f' ())) :
    TwinO k Rl' (must b >>= f) (must b >>= f') := by
  unfold must; split_ifs with e
  · simpa using h' e
  · exact .ret .none
theorem twinO_got' (x : Option α) : TwinO k Eq (got x : Act T α) (got x) := twinO_mk (.ret rfl)
theorem twinO_up {p : Low T α} (h : Twin k Eq p p) : TwinO k Eq (up p) (up p) := twinO_lift h
end Rime.BoundSessions.Keygen
