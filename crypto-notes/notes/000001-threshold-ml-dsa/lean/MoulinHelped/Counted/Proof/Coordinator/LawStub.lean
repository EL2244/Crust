import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Counted.Proof.Programs.AlgVals
import MoulinHelped.Counted.Proof.Programs.BoxHash
import MoulinHelped.Counted.Proof.Programs.ByteLeanCut
import MoulinHelped.Counted.Proof.Programs.GameBill
import MoulinHelped.Counted.Proof.Programs.SeatTask
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Proof.Simulation.LinkPlan
open Cost
noncomputable section
namespace MoulinHelped.Counted.Cheaters
open Classical Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open Quantum (Same)
open Common (Sends)
open Moulin.Proof.Box (X)

abbrev NoZ := (Empty ⊕ Empty) ⊕ Empty
abbrev NoV : NoZ → Type := Two (Two Nothing Nothing) Nothing
variable (e : NoZ → ℕ × Val)
theorem top_inj {Z : Type} {e' : Z → ℕ × Val} (h : Injective e') : Injective (Sum.elim e e') :=
  Injective.sumElim (by rintro ((u | u) | u) <;> exact u.elim) h (by rintro ((u | u) | u) <;> exact u.elim)
end MoulinHelped.Counted.Cheaters
