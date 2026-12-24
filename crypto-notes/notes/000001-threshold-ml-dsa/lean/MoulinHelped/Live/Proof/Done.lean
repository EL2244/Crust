import MoulinHelped.Live.Network
import MoulinHelped.Live.Proof.Entries
import MoulinHelped.Live.Proof.Invariant
import MoulinHelped.Live.Proof.MiddleGame
/-! # What the network must complete, and what that gives in the middle game -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- The replies of a short session carry no private part, and the first three are the sums of the signers' messages and the
coordinator's term. -/
def SessionRecord.TrueSums (w : SessionRecord G) : Prop := (∀ sn ∈ w.seen, ∀ j, (sn.view.priv j).received = 0) ∧
  ∀ n < 3, (w.round n).view.broadcast.sum = ∑ j ∈ w.batch.task.signers, ((w.round n).messages j).sum + (w.round n).fitted.getD 0 0
/-- The key lies on the committee, the records name n batches, and each record is a session on the message under the key,
in a batch without packing on honest rounding parties, with the least attempt that is not void. A short session
has honest parties and true sums. -/
def Done (ρ : ℕ) (m : Bytes) (n : ℕ) (o : Output G) : Prop := o.1.1.committee = ρ ∧ n ≤ #(o.2.1.map (·.batch.transcript.sid)).toFinset ∧
  ∀ w ∈ o.2.1, w.msg = m ∧ w.ready.key = o.1.1 ∧ w.batch.task.slots = 0 ∧ Disjoint w.batch.task.rounders G.corrupt ∧
    (w.fast → Disjoint w.batch.task.parties G.corrupt ∧ w.TrueSums) ∧
    ∃ τ ∈ w.attempts, w.batch.revealed τ ≠ none ∧ ∀ τ' < τ, w.batch.revealed τ' = none

/-- A batch without packing, of honest parties, has committed with void attempts alone. -/
def Void (z : GameState G) : Prop := ∃ a ∈ z.1.runs, (a.transcript.task matches .batch ..) ∧ a.transcript.task.slots = 0 ∧ Disjoint a.transcript.task.parties G.corrupt ∧
  ∃ κ ∈ a.result, ∀ τ < 32, κ.revealed τ = none
/-- The chance that all runs of key generation fail is at most ε. -/
def KeyEnds (D : Driver G) (n : ℕ) (ε : ℝ) : Prop := (game fun (o : Output G) _ => pure (decide (o.1.1.committee ≠ D.committee))).chance (network D n) ≤ ε
/-- The chance that a batch commits with void attempts alone is at most ε. -/
def VoidRare (D : Driver G) (n : ℕ) (ε : ℝ) : Prop := (Correct.watched fun (_ : Output G) z => pure (decide (Void z))).chance (network D n) ≤ ε
/-- Done fails only if key generation fails, a batch ends by chance or is void, or the check errs. -/
def Completes : Prop := ∀ (G : Setup) ρ runs tries search m late fast n εk εv, G.Ok → Room G ρ runs n → Choice G ρ late → let D : Driver G := oneSession ρ runs tries search m late fast
  KeyEnds D n εk → VoidRare D n εv → (game fun o _ => pure (decide ¬ Done ρ m n o)).chance (network D n) ≤
    εk + εv + checkError G + blameError G + (n + 1) / 2 ^ (22.88 : ℝ)

/-- What the record w of a session gives at the end z, where no is the number of its batch among the commits and τ an
attempt of it. -/
def Stands (g : Oracles) (z : World G × State G × Bool) (w : SessionRecord G) (no τ : ℕ) : Prop :=
  let v : Correct.Phase G := { w.phase τ with no := no }; let M := g (.a v.key.rho)
  ∃ a, v.Ready (z.1, z.2.1) M a ∧ v.pub = pubOf z.1 a.transcript v.told τ ∧
    ∀ ds, Well z.1 g z.2.1 ds → ∀ C ∈ (z.1.crowds ds)[no]?, C.Under v.d ∧ C.at v.d = 3 ∧
      (C.taken g v.d v.key ≠ [] → ∃ E, RanOut v (z.1, z.2.1) M (Correct.picksAt g v) a E)
/-- In the middle game, on each path that is not lost, Done gives n committed batches, the outcomes of each record among
the outputs, and for each committed batch a record of a session on the message that stands in the final state. -/
def Link (A : Adversary G (Output G)) (Done : Output G → Prop) (m : Bytes) (n : ℕ) : Prop :=
  ∀ g : Oracles, ∀ r ∈ (fixed g ((A ()).serve middleHost (World.empty, GameState.init.2, false))).support, let o := r.1; let z := r.2
    z.2.2 = false → Done o →
    n ≤ z.1.committed.countP (·.1.1 matches .batch ..) ∧ (∀ w ∈ o.2.1, ∃ l ∈ (fixed g w.outcomes).support, l ⊆ o.2.2) ∧
    ∀ (no : ℕ) I x, z.1.committed[no]? = some (I, x) → (I.1 matches .batch ..) → Disjoint I.1.rounders G.corrupt ∧
      ∃ w ∈ o.2.1, ∃ τ ∈ w.attempts, w.msg = m ∧ w.ready.key = o.1.1 ∧ w.batch.revealed τ ≠ none ∧ (∀ τ' < τ, w.batch.revealed τ' = none) ∧
        Stands g z w no τ
/-- The link holds for the network. -/
def Linked : Prop := ∀ (G : Setup) (D : Driver G) m n, G.Ok → Link (network D n) (Done D.committee m n) m n
end MoulinHelped.Live
