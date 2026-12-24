import Refine.MoulinMajorityFull.Proof.JoinBase
import Refine.MoulinMajorityFull.Proof.StartOnline
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

def OnlineOk (s : OnState G) (H : Here G) (pool : ReadyBatch) (data : Bytes) (ts : List ℕ) (msg : Bytes) : Prop :=
  ∃ rid ts', decodeParts data = some [rid, ts', msg] ∧ rid = H.l.sid ∧ ts' = counted (ts'.tail.map (·.val)) ∧
    ts = ts'.tail.map (·.val) ∧ ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧
    s.1.2.2.2.attemptsSpent + (if H.l.task.IsLeader H.l.party then ts.length else 0) ≤ G.maxAttempts

def onlineFin (b : Bool) : PostCommit G (Option ReadyBatch) := (fun _ => none) <$> failOnFalse b

end Refine.MoulinMajorityFull
