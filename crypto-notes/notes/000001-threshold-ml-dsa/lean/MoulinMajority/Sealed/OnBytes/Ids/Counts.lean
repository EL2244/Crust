import MoulinMajority.Sealed.OnBytes.Ids.Statement
/-! # The sealed game on bytes, with two counts of identifiers

`Ids/Statement` charges each identifier a batch of 32 attempts. Here batches are charged to all identifiers, and attempts only to those under which the least honest
signer of the batch has stepped, as the game over ideal channels counts attempts at that party. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Ids
open Classical Common Common.Threshold Finset
open MoulinMajority.Sessions (types Driver startsBatch)
variable {G : Setup} {V α : Type} {D : Form G V}

/-- Party j is the honest signer of the batch t with the lowest index. -/
def Least (j : Party G) (t : Task G) : Prop := t matches .batch .. ∧ (t.signers \ G.corrupt).min = some j
/-- The identifiers under which the least honest signer has stepped. -/
def led (w : Log (layered D)) : Finset Dig :=
  (w.events.filterMap fun | .step j _ _ (_, some (t, rid, _)) _ => if Least j t then some rid else none | _ => none).toFinset
/-- The goal is reached with at most S identifiers, of which the least honest signer has stepped under at most T. -/
def few (S T : ℕ) (win : Goal (layered D) α) : Goal (layered D) α := fun a g => do pure ((← win a g) ∧ #(ids g.log) ≤ S ∧ #(led g.log) ≤ T)
/-- The set-up is as in Sessions.Room. The caps leave room for S + 1 batches with a run at each machine, and for the attempts of T + 1 batches. -/
def Space (E : Driver G V) (n₀ M₀ S₀ S T : ℕ) : Prop := Law.Calls startsBatch E 0 ∧ Law.Calls Move.isOra E n₀ ∧ Law.Calls (!Move.isOra ·) E M₀ ∧
  Law.Calls (· matches .start ..) E S₀ ∧ S₀ + G.n * (S + 1) ≤ G.maxRuns ∧ S + 1 ≤ G.maxBatches ∧ 32 * (T + 1) ≤ G.maxAttempts
/-- The premises for these counts, n calls and M steps. -/
def Suffices (D : Form G V) (n₀ M₀ S₀ S T n M : ℕ) : Prop := G.Ok ∧ Space D.driver n₀ M₀ S₀ S T ∧ Clean.Sizes G (moves M₀ M) ∧ n + n₀ + own G M ≤ 2 ^ 258
end MoulinMajority.Sealed.OnBytes.Ids
