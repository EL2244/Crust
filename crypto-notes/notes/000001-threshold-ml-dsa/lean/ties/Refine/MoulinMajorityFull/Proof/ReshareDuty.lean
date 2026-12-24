import Refine.MoulinMajorityFull.Proof.KeyShareWrite
import Refine.MoulinMajorityFull.Proof.LocalRuns
import Rust.MoulinMajorityFull.Types.ResharingApproval
open Common _root_.Rust MoulinMajority
open moulin_majority_full.key_share
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

def hostOf (d : Bytes) (i : Party G) : Bytes := hostAt d (G.point i - 1)

structure ReshareDuty (H : Here G) (record1 : KeyShare) (new : Committee) (r : Saved) (d : Duty G) : Prop where
  keyShare : KeyShareIs X.toTables record1 r
  party : r.party = G.point H.l.party
  held : ∀ i ∈ H.l.task.parties, i ≠ H.l.party → r.pair (G.point i) = d.keys i
  share : d.share = r.share
  oldFits : CommitteeFits (bytes record1.committee.val)
  newFits : CommitteeFits (bytes new.val)
  hostsOld : ∀ i ∈ H.l.task.parties, d.hostKey i = hostOf (bytes record1.committee.val) i
  hostsNew : ∀ i ∈ H.l.task.receivers, d.hostKey i = hostOf (bytes new.val) i

structure JoinDuty (H : Here G) (task1 : task.Task) (joining : resharing.approval.Joining) (d : Duty G) : Prop where
  oldFits : CommitteeFits (bytes joining.old.val)
  newFits : CommitteeFits (bytes joining.new.val)
  hostsOld : ∀ i ∈ H.l.task.parties, d.hostKey i = hostOf (bytes joining.old.val) i
  hostsNew : ∀ i ∈ H.l.task.receivers, d.hostKey i = hostOf (bytes joining.new.val) i
  committee : d.committee = bytes joining.new.val
  point : d.point = G.point H.l.party
  origin : d.origin = (asked task1).keyShare.getD []
  share : d.share = 0
  keys : d.keys = fun _ => []

end Refine.MoulinMajorityFull
