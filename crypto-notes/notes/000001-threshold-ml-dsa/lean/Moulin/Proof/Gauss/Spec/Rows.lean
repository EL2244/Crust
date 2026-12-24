import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
noncomputable section
namespace Shared.Gauss.Top
open Classical Function Common Quantum
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}

def Asks (F : (I → Prog Q R α) → I' → Prog Q' R' α') (o : Q → Bool) (n : ℕ → ℕ) : Prop :=
  ∀ A N, Sends o A N → ∀ i, Law.Calls (fun _ => true) (F A i) (n N)
end Shared.Gauss.Top
