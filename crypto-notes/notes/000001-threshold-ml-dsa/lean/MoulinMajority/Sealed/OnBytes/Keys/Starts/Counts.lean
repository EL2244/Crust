import MoulinMajority.Sealed.OnBytes.Keys.Claims
import MoulinMajority.Sealed.OnBytes.Ids.Counts
/-! # Key generation on bytes, with two counts of identifiers

`Keys/Terms` charges each step a batch of 32 attempts. Here runs and batches are charged to identifiers, and attempts only to those under which the least honest signer of a batch has stepped. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Starts
open Classical Common Common.Threshold Finset
open MoulinMajority.Sealed.OnBytes.Ids (Least)
variable {G : Setup} {α : Type} {W : Wire G}

/-- The identifiers under which a party has stepped on a task, where party and task meet P. -/
def marked (P : Party G → Task G → Prop) (w : Log (layered W)) : Finset Dig :=
  (w.events.filterMap fun | .step j _ _ y _ => y.mark.bind fun z => if P j z.1 then some z.2.1 else none | _ => none).toFinset
/-- At most S identifiers occur in the record, those of key generation included, and the least honest signer of a batch has stepped under at most T. -/
def Scarce (S T : ℕ) (w : Log (layered W)) : Prop := #(marked (fun _ _ => True) w) ≤ S ∧ #(marked Least w) ≤ T
/-- The goal is reached within these counts. -/
def few (S T : ℕ) (win : Goal (layered W) α) : Goal (layered W) α := fun a g => do pure ((← win a g) ∧ Scarce S T g.log)
/-- The caps leave room for S + 1 batches or key generations with a run at each machine, and for the attempts of T + 1 batches. -/
def Space (G : Setup) (S T : ℕ) : Prop := G.Ok ∧ G.n * (S + 1) ≤ G.maxRuns ∧ S + 1 ≤ G.maxBatches ∧ 32 * (T + 1) ≤ G.maxAttempts
/-- The premises for these counts, n calls and M steps. -/
def Suffices (G : Setup) (S T n M : ℕ) : Prop := Space G S T ∧ Clean.Sizes G (moves M) ∧ n + own G M ≤ 2 ^ 258
end MoulinMajority.Sealed.OnBytes.Keys.Starts
