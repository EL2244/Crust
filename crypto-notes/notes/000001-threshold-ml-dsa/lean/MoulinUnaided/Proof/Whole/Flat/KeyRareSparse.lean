import Moulin.Proof.Engine.Inner
import MoulinUnaided.Proof.Whole.Flat.KeySplit
import MoulinUnaided.Whole.Game
open MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.Real
noncomputable section
namespace MoulinUnaided.Whole.Lines.Key
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open Moulin.Proof.Box (X)

def Most {Q β : Type} {R : Q → Type} (c : (x : Q) → R x → Bool) : Prog Q R β → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, n => ∀ b, Most c (k b) n
  | .ask x k, n => ∀ r, (c x r).toNat ≤ n ∧ Most c (k r) (n - (c x r).toNat)
variable {G : Setup} {l : Places} {last : Unit → State G → X Bool}
def took {k : Committees.Kit G} : (x : OneWorld.Call k (world l k last)) → x.Reply → Bool | .take _, r => r.isSome | _, _ => false
def tookOne {k : Setting.Kit G} : (x : Real.Call l k last) → Real.Reply l k last x → Bool | .inl (.take _), r => r.isSome | _, _ => false
def Sparse : Prop := ∀ (G : Setup) l (last : Unit → State G → X Bool) (idle : Party G × Moulin.Engine.Task (eng G)) n, Idle 0 idle →
  (∀ (k : Committees.Kit G) (A : OneWorld.Player k (world l k last)), (∀ i, Most took (A i) n) →
    (crowd l k.nb last n).chance (OneWorld.hashless A 0) = 0) ∧
  ∀ (k : Setting.Kit G) (A : Real.Player l k last), (∀ i, Most tookOne (A i) n) → (crowd l k.nb last n).chance (Real.hashless A) = 0
end MoulinUnaided.Whole.Lines.Key
