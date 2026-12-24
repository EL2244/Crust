import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Counted.Proof.Programs.AlgVals
import MoulinMajority.Counted.Proof.Programs.BoxHash
import MoulinMajority.Counted.Proof.Programs.ByteStub
import MoulinMajority.Counted.Proof.Programs.GameBill
import MoulinMajority.Counted.Proof.Programs.SeatTask
import MoulinMajority.Proof.Packed.SizeForms
open Cost
noncomputable section
namespace MoulinMajority.Counted.Cheaters
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Quantum (Same)
open Common (Sends)
open Moulin.Proof.Box (X)

abbrev NoZ := (Empty ⊕ Empty) ⊕ Empty
abbrev NoV : NoZ → Type := Two (Two Nothing Nothing) Nothing
variable (e : NoZ → ℕ × Val)
theorem top_inj {Z : Type} {e' : Z → ℕ × Val} (h : Injective e') : Injective (Sum.elim e e') :=
  Injective.sumElim (by rintro ((u | u) | u) <;> exact u.elim) h (by rintro ((u | u) | u) <;> exact u.elim)
end MoulinMajority.Counted.Cheaters
