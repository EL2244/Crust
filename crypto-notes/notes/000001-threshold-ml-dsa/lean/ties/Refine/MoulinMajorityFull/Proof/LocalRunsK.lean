import Refine.MoulinMajorityFull.Proof.LocalRuns
/-! # A batch that also gives the outputs kept at its commit point -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof
variable {G : Setup} (K : Kem)

/-- The end of a batch, with the output shares keep beside the ready batch. A last message passes unchanged. -/
def withKeep (keep : OutputShares) : Last ReadyBatch → Last (ReadyBatch × OutputShares) | .done p => .done (p, keep) | .last m => .last m
def batchRunK (d : Duty G) (key : KeyInfo) : Run G (Last (ReadyBatch × OutputShares)) := do
  setup K d
  let H ← get
  match ← early K (H.l.task.plan.party H.l.task H.l.party) with
  | .done κ => do
    let keep ← pass κ d.share
    let H ← get
    withKeep keep <$> late K keep (serve d keep) (openMaskedKey H.l.task H.l.party key (H.reply 4).word κ.revealed)
  | .last m => pure (.last m)

end Refine.MoulinMajorityFull
