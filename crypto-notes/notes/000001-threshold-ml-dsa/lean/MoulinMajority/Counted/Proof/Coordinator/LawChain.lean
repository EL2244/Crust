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
import MoulinMajority.Counted.Proof.Programs.LawMaskBase
import MoulinMajority.Counted.Proof.Programs.SeatTask
import MoulinMajority.Model.Bytes.Combined
import MoulinMajority.Proof.Packed.SizeForms
noncomputable section
namespace MoulinMajority.Counted.Cheaters.Chain
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common MoulinMajority.Counted.Programs
open Quantum (Same)
open Common (Layer Nothing Sends)
open Moulin.Proof.Box (X)
open MoulinMajority.OnBytes (End front lost)
variable {G : Setup}

theorem lost_true (level : ℕ) (o : Approvals.LayerOutput G (End G)) (s : State G) (h : ¬ (s.stored.map (·.1)).Nodup) : Leaves (· = true) (lost level o s) :=
  Mask.leaves_bind (Mask.leaves_any _) fun _ _ => Mask.leaves_bind (Mask.leaves_any _) fun _ _ => Mask.leaves_bind (Mask.leaves_any _) fun _ _ => by
    have : OnBytes.SharesMisfiled o.2.2 s := fun c => h c.1
    change _ = true
    simp [this]
end MoulinMajority.Counted.Cheaters.Chain
