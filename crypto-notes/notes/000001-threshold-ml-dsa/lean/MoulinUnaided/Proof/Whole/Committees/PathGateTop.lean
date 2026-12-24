import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.EndCountCost
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.EngineWitness.CopyRound
import MoulinUnaided.Proof.Signer.E.LinkWitWalk
import MoulinUnaided.Whole.Pairwise.Prf
open Common Common.Hop MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit.Gate
open Classical Finset
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew together_round)
variable {G : Box.Setup}
  {j h : Box.Party G}

theorem pos_of_walk {I Q α : Type} {R : Q → Type} (Γ : Game I R α) {O : (y : Empty ⊕ Γ.Z) → Two Nothing Γ.V y}
    (hO : ∀ z, O (.inr z) ∈ (Γ.ν z).support) {A i t₀ a t} (start : Walk O (Γ.first ()) (i, t₀)) (run : Under O Γ.host (A i) t₀ a t)
    (last : Walk O (Γ.last a t) true) : 0 < Γ.chance A := by
  rw [chance_eq]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Walk.lazy (O := fun z => O (.inr z)) hO ?_ _ nofun)) (PMF.apply_ne_top _ _)
  have up {β : Type} {p} {a : β} (h : Walk O p a) : Walk (fun z => O (.inr z)) (raise p) a :=
    Walk.via (fun | .inl e => e.elim | .inr z => Walk.call (O := fun z => O (.inr z)) z) h
  refine (up start).bind (Walk.bind (a := (a, t)) ?_ (up last))
  have := up run
  rw [raise] at this
  erw [Hop.via_serve] at this
  exact this
end MoulinUnaided.Whole.Committees.Wit.Gate
