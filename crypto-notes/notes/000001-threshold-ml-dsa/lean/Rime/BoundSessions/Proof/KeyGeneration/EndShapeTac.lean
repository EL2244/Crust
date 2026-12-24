import Rime.BoundSessions.Proof.KeyGeneration.EndSpec
import Rime.Proof.KeyGeneration.EndShapeTac
namespace Rime.BoundSessions.Keygen.Shape
export Rime.Keygen.Shape (Gives gives_bind gives_fail gives_ite gives_pure)
end Rime.BoundSessions.Keygen.Shape
noncomputable section
namespace Rime.BoundSessions.Keygen.Shape
open Classical Function Shared.Games Shared.GamesRime Common
variable {Q α β ι : Type} {R : Q → Type}
variable {f : α → OptionT (Prog Q R) β}

variable {P : α → Prop} {P' : β → Prop}
variable {G : Setting} {T : Signer G}
theorem gives_must {b : Prop} {f : Unit → Act T β} (h : b → Gives P' (f ())) : Gives P' (must b >>= f) :=
  gives_bind (P := fun _ => b) (gives_ite (fun e => gives_pure e) fun _ => gives_fail) fun _ e => h e
end Rime.BoundSessions.Keygen.Shape
