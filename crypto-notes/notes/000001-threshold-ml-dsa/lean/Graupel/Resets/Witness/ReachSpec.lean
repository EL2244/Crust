import Graupel.Resets.Statement.Game
/-! # Graupel under copies: the reach of the budget

The claims speak of last states of the game and of no run. They show how far the budget reaches, in both directions. -/
noncomputable section
namespace Graupel.Resets.Reach
open Classical Finset Function Common

/-- If a task has one honest signer, the budget asks this signer to be good for each list that it keeps. -/
def Lone : Prop := ∀ (E : Evaluator) (w : World E) C (t : Task) i s L, t.signers \ C = {i} → w.Keeps ⟨i, s, t⟩ L → w.Budget C →
  w.Good i t L
/-- One joined list with no good signer voids the verdict, for each message and each count. -/
def Global : Prop := ∀ (E : Evaluator) (F : Primitives E) C (w : World E) t L k (f : Bytes × Sig), w.Joined C t L →
  (∀ g ∈ t.signers \ C, ¬ w.Good g t L) →
  verdict F C call k f w = (fun _ => false) <$> accepts (fun x => call (Oracle.H x)) 55 w.table.pk f.1 f.2
/-- The budget holds if the corrupt parties and the parties H that can be hit number fewer than T together, where each
task has T signers or more, as step B1 tests. -/
def Threshold : Prop := ∀ (E : Evaluator) (w : World E) (C H : Finset Party) T, #(C ∪ H) < T →
  (∀ p ∈ w.procs, T ≤ #p.start.task.signers) → (∀ x : Start, x.party ∉ H → w.Chain x) → w.Budget C
/-- Two processes of one start that go on from one history with different attempts break the chain, although no attempt
is opened twice. They may have taken further steps. -/
def Restore : Prop := ∀ (E : Evaluator) (w : World E), ∀ p ∈ w.procs, ∀ p' ∈ w.procs, ∀ h r r' S rid (I I' : Finset Attempt) m m',
  p'.start = p.start → I.Nonempty → Disjoint I I' → (r, .sign S rid I m) :: h <:+ p.history →
  (r', .sign S rid I' m') :: h <:+ p'.history → ¬ w.Chain p.start
/-- A repeated string or a copy on equal inputs costs nothing, and the budget holds while no process has kept a list. -/
def Free : Prop := ∀ (E : Evaluator) (w : World E) C,
  ((∀ p ∈ w.procs, ∀ p' ∈ w.procs, p.start = p'.start → p.history = p'.history) → w.Budget C) ∧
  ((∀ p ∈ w.procs, ∀ L, ¬ p.Keeps L) → w.Budget C)
def Claims : Prop := Lone ∧ Global ∧ Threshold ∧ Restore ∧ Free
end Graupel.Resets.Reach
