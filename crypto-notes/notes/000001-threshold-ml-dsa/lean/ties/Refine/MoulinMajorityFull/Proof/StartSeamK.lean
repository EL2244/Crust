import Refine.MoulinMajorityFull.Proof.LocalRunsK
import Refine.MoulinMajorityFull.Proof.StartSeam
/-! # A batch after its steps before the commit point -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof
variable {G : Setup} (K : Kem)

/-- What a batch does once its steps before the commit point have ended. A party that keeps outputs commits, opens the
masked key and ends with the ready batch and its output shares. A helper's last message ends its run. -/
def batchRestK (d : Duty G) (key : KeyInfo) : Last (PrepResult G) → Run G (Last (ReadyBatch × OutputShares))
  | .done κ => do
    let keep ← pass κ d.share
    let H ← get
    withKeep keep <$> late K keep (serve d keep) (openMaskedKey H.l.task H.l.party key (H.reply 4).word κ.revealed)
  | .last m => pure (.last m)
theorem batchRunK_eq (d : Duty G) (key : KeyInfo) : batchRunK K d key =
    (do setup K d; let H ← get; early K (H.l.task.plan.party H.l.task H.l.party) >>= batchRestK K d key) := by
  unfold batchRunK; congr 1
theorem withKeep_late (keep keep' : OutputShares) (sv : (x : Ask) → Run G x.Ans) (F : PostCommit G ReadyBatch) :
    withKeep keep <$> late K keep' sv F = late K keep' sv ((·, keep) <$> F) := by
  rw [late, late, lateP_map, map_eq_pure_bind]
  congr 1; funext e; cases e <;> rfl
end Refine.MoulinMajorityFull
