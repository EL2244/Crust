import Refine.MoulinMajority.Join.Base
import Refine.MoulinMajority.Join.StartOnline
open MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

def OnlineOk (s : OnState G) (H : Here G) (pool : ReadyBatch) (data : Bytes) (ts : List ℕ) (msg : Bytes) : Prop :=
  ∃ sid ts', decodeParts data = some [sid, ts', msg] ∧ sid = H.l.sid ∧ ts' = counted (ts'.tail.map (·.val)) ∧
    ts = ts'.tail.map (·.val) ∧ ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧
    s.1.2.2.2.attemptsSpent + (if H.l.task.IsLeader H.l.party then ts.length else 0) ≤ G.maxAttempts

def onlineOut : Last Bool → Option Bytes | .last m => some m | .done _ => none
def onlineFin (b : Bool) : PostCommit G (Option ReadyBatch) := (fun _ => none) <$> failOnFalse b

end Refine.Moulin
