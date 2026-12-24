import MoulinHelped.Fallback.Statement
/-! # The fallback: no two kept records with attempts are equal

The first reply of a batch holds the nonces of its parties. Two kept phases that begin with the same reply share no attempt, so no
record with an attempt is kept twice.

Limits. No claim ties the record of a short phase with a corrupt signer or helper to a run. So a record that copies an earlier one under another first
reply would meet this claim, and the claims on the log read such records and not runs. The claim rests on the model's nonces (the
numbers of runs, and 0 for corrupt parties) and on the coordinator's own filter of attempts, and not on the parties' rule that an
attempt is spent once. A corrupt signer can still have one signature counted twice. Each witness keeps one phase, so none meets the premise. -/
open Common
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
open Classical Finset Shared.Games Moulin.Proof Correct
variable {G : Setup}

/-- Two kept phases of either kind whose transcripts begin with the same reply share no attempt. -/
def Apart (M : Memory G) : Prop := (M.ended ++ M.short).Pairwise fun v w =>
  (v.1 0).d.past.getLast? = (w.1 0).d.past.getLast? → (v.1 0).attempts.Disjoint (w.1 0).attempts
/-- This holds at the end of each run beside the coordinator. -/
def KeptApart : Prop := ∀ (G : Setup) (B : Cheaters G) n L, G.Ok → (watched fun y _ => pure (decide ¬ Apart y.2)).chance (beside B n L) = 0
end MoulinHelped.Fallback
