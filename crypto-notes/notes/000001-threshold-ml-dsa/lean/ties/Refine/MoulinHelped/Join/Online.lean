import Refine.MoulinHelped.Join.Base
import Refine.MoulinHelped.Join.StartOnline
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

def OnlineOk (s : OnState G) (H : Here G) (pool : ReadyBatch) (data : Bytes) (ts : List ℕ) (msg : Bytes) (kind : Fin 256) : Prop :=
  ∃ sid ts', decodeParts data = some [sid, ts', msg, [kind]] ∧ sid = H.l.sid ∧ ts' = counted (ts'.tail.map (·.val)) ∧
    ts = ts'.tail.map (·.val) ∧ (ts.length ∈ Icc 1 32 ∧ H.l.attempts = 0) ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧
    s.1.2.2.2.attemptsSpent + (if H.l.task.IsSpender H.l.party then ts.length else 0) ≤ G.maxAttempts

def onlineOut : Last Bool → Option Bytes | .last m => some m | .done _ => none
def onlineFin (b : Bool) : PostCommit G (Option ReadyBatch) := (fun _ => none) <$> failOnFalse b

end Refine.Helped
