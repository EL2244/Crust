import MoulinHelped.Live.Proof.Done
/-! # Batches that end by chance cost time alone: the steps -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live.Hints
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

/-- The number of batches that ended with an empty finding. -/
def empties (o : Output G) : ℕ := o.1.2.2.1.countP fun x => decide ¬ x.2.Nonempty
/-- Each batch that did not end with an empty finding has its session, and at most k ended so. -/
def Enough (ρ : ℕ) (m : Bytes) (n k : ℕ) (o : Output G) : Prop := Done ρ m (n - empties o) o ∧ empties o ≤ k
/-- More than k batches end with an empty finding with chance at most n 2^-22.88 / (k + 1). -/
def FewEmpty : Prop := ∀ (G : Setup) (D : Driver G) (n k : ℕ), G.Ok →
  (game fun (o : Output G) _ => pure (decide (k < empties o))).chance (network D n) ≤ n / ((k + 1) * 2 ^ (22.88 : ℝ))
/-- Each batch that does not end with an empty finding has its session, unless key generation fails, a batch is void or the check errs.
The driver asks for eight attempts or more. -/
def CompletesFew : Prop := ∀ (G : Setup) ρ runs tries search m late fast n εk, G.Ok → Room G ρ runs n → Choice G ρ late → tries ∈ [8, 12, 16, 20, 24, 28, 32] →
  let D : Driver G := oneSession ρ runs tries search m late fast
  KeyEnds D n εk → (game fun o _ => pure (decide ¬ Done ρ m (n - empties o) o)).chance (network D n) ≤ εk + n / 2 ^ 53 + checkError G
/-- A batch with an empty finding commits nothing, so each batch that commits has a record. -/
def LinkedMost : Prop := ∀ (G : Setup) (D : Driver G) m n k, G.Ok → Link (network D n) (Enough D.committee m n k) m (n - k)
end MoulinHelped.Live.Hints
