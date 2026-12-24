import Refine.MoulinMajorityFull.Proof.BatchEarlyOutIs
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.ClassDist
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Refine.MoulinMajorityFull.Proof.Task
import Refine.MoulinMajorityFull.Proof.WireReaders
import Refine.MoulinMajorityFull.Proof.WireRounds
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def checkedPiece (t : MoulinMajority.Task G) (i : Party G) : PreCommit G (Outputs Affine × Broadcast G) := do
  let _ ← exchange {}
  let (out, seen, n, r) ← batchShows t i
  t.plan.check t i seen n
  pure (out, r)

def Checked (r : core.result.Result batch.Outputs End) (L' : link.Link) (v : Last (Outputs Affine × Broadcast G) × Here G) :
    Prop :=
  match v.1 with
  | .done (out, r3) => ∃ outs word dz, r = .Ok outs ∧ OutputsIs v.2.l.task v.2.l.party outs out r3 word dz (some v.2.own) ∧
      LinkIs L' v.2 .shows
  | .last _ => False

end Refine.MoulinMajorityFull.Batch
