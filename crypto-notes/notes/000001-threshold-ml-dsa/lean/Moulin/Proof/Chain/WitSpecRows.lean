import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
noncomputable section
namespace Moulin.Proof.Chain
open Function Common
open Common (Layer Sends)
def Inside {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) :
    Prop := let m := Sum.elim o' fun _ : L.Z => true
  ∃ (A : Quantum.Attacker I Q R α) (code : (β : Type) → β → A.S.V), A.Caps o 1 1 1 0 ∧ ¬ A.Caps o 1 0 1 0 ∧ Sends o A.shadow 0 ∧
    Sends o (fun j => (A.tree j).skel) 0 ∧ A.Usual o (fun x => code (R x)) 1 1 0 ∧ (∀ x, o x → Injective (code (R x))) ∧
    (∀ y, m y → Injective (code (Two R' L.V y))) ∧ ∃ host : ∀ y, Unit → PMF (Two R' L.V y × Unit), Quantum.Still m host
end Moulin.Proof.Chain
