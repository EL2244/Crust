import Rime.Counted.Proof.Library.Run.Base
noncomputable section
namespace Rime.Counted.Library
open Classical Function Common
variable {Q₀ Q Q' : Type} {R : Q → Type}

instance lawful : LawfulMonad (Prog Q R) :=
  LawfulMonad.mk' _ (fun p => bind_ret' p) (fun _ _ => rfl) fun p f g => bind_assoc' p f g

end Rime.Counted.Library
