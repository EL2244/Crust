import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.EngineWitness.CopyRound
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Proof.Signer.E.LinkWitWalk
import MoulinUnaided.Whole.Pairwise.Prf
open Common
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit.Gate
open Classical Finset
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open _root_.Common (Two ofCoins right)
open _root_.Common (Nothing)
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf crew)

section
variable {Z Z₀ β : Type} {W : Z → Type} {W₀ : Z₀ → Type} (O₀ : (z : Z₀) → W₀ z) (O : (y : Empty ⊕ Z) → Two Nothing W y)
def outer : (y : Empty ⊕ Z₀ ⊕ Z) → Two Nothing (Two W₀ W) y | .inl e => e.elim | .inr (.inl z) => O₀ z | .inr (.inr z) => O (.inr z)
variable {O₀ O}
theorem walk_right {p : Prog (Empty ⊕ Z) (Two Nothing W) β} {a} (h : Walk O p a) : Walk (outer O₀ O) (right p) a := by
  induction h with
  | ret a => exact .ret a
  | draw b hb _ ih => exact .draw b hb ih
  | @ask y k a _ ih => rcases y with e | y; exacts [e.elim, .ask ih]
end
theorem comp_walk {I I' Q Q' β β' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R β I' R' β'} {Γ : Game I' R' β'}
    {O₀ O x y s s' f r s''} (e : L.host x s = f <$> call (Sum.inl y)) (a : Walk O (Γ.host y s') (r, s'')) :
    Under (outer O₀ O) (L.comp Γ).host (call x) (s, s') (f r).1 ((f r).2, s'') := by
  refine Under.call (Walk.map (a := (f r, s'')) _ ?_)
  show Walk _ ((L.host x s).serve _ _) _
  rw [e]; exact (walk_right a).bind (.ret _)

end MoulinUnaided.Whole.Committees.Wit.Gate
