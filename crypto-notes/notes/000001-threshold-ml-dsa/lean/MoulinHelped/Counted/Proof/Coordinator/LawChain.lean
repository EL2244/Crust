import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Counted.Proof.Programs.AlgVals
import MoulinHelped.Counted.Proof.Programs.BoxHash
import MoulinHelped.Counted.Proof.Programs.ByteLeanCut
import MoulinHelped.Counted.Proof.Programs.GameBill
import MoulinHelped.Counted.Proof.Programs.LawMaskBase
import MoulinHelped.Counted.Proof.Programs.SeatTask
import MoulinHelped.Model.Bytes.Combined
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Proof.Simulation.LinkPlan
noncomputable section
namespace MoulinHelped.Counted.Cheaters.Chain
open Classical Function Shared.Games Moulin.Proof MoulinHelped Common MoulinHelped.Counted.Programs
open Quantum (Same)
open Common (Layer Nothing Sends)
open Moulin.Proof.Box (X)
open MoulinHelped.OnBytes (End front lost)
variable {G : Setup}

theorem lost_true (level : ℕ) (o : Approvals.LayerOutput G (End G)) (s : State G) (h : ¬ (s.stored.map (·.1)).Nodup) : Leaves (· = true) (lost level o s) :=
  Mask.leaves_bind (Mask.leaves_any _) fun _ _ => Mask.leaves_bind (Mask.leaves_any _) fun _ _ => Mask.leaves_bind (Mask.leaves_any _) fun _ _ => by
    have : OnBytes.SharesMisfiled o.2.2 s := fun c => h c.1
    change _ = true
    simp [this]
end MoulinHelped.Counted.Cheaters.Chain
