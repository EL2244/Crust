import Common.Hops.Proof.Eval
import Common.Tools.Prog
import MoulinUnaided.Whole.Digest.Chain
import MoulinUnaided.Whole.Pads
open MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Late
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Move Code simulator)
open MoulinUnaided.Whole.Pairwise (Slot)
open MoulinUnaided.Whole.DigestLayer (In Hashed)
open Common (Layer Nothing onBelow)
open Moulin.Proof.Box (X)

def Shape {I Q β I' Q' β' D : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R β I' R' β') (o : Q → Bool) (o' : Q' → Bool)
    (data : L.σ → D) (c : ℕ → ℕ) (w m : ℕ) : Prop :=
  (∃ ans, L.Reads o o' data ans c) ∧ L.Steps o (Sum.elim o' fun _ => true) (fun _ => True) w ∧
    L.Steps o (onBelow (!o' ·)) (fun _ => True) m

abbrev Bytewise (ι : Type) := MoulinUnaided.Whole.DigestLayer.Reads (Pad := MoulinUnaided.Whole.PadLayer.Long) (Share := Vec 5 Fq) (Long := MoulinUnaided.Whole.PadLayer.Long) ι
def Names {κ X β : Type} {V : κ × X → Type} (n : ℕ) : Prog (κ × X) V β → Finset κ → Prop
  | .ret _, S => S.card ≤ n
  | .draw p f, S => ∀ b ∈ p.support, Names n (f b) S
  | .ask y f, S => ∀ r, Names n (f r) (insert y.1 S)
end Moulin.Proof.Late
