import MoulinMajority.Witness.Controls.RunFitWalk
noncomputable section
namespace MoulinMajority.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def pastOf (T : Table G3) : ℕ → List (Broadcast G3)
  | 0 => []
  | n + 1 => walkReply T n (walkFlows T n) :: pastOf T n
def stage (n c : ℕ) (j : Party G3) : ℕ := if j.val < c then n + 1 else n
def ownRun (T : Table G3) (m : ℕ) (j : Party G3) : Private G3 × (ℕ → Pair) :=
  (⟨fun _ => none, if 2 ≤ m then (heldT T j).received else 0, ∅⟩, 0)
def rid3 (T : Table G3) : SessionId G3 :=
  (t3, fun j => if j ∈ t3.parties ∪ t3.receivers then some ((walkReply T 0 (walkFlows T 0)).nonces j) else none,
    (walkReply T 0 (walkFlows T 0)).sid)

structure Inv4 (T : Table G3) (n c : ℕ) (w : World G3) : Prop where
  len : w.runs.length = 4
  runs : ∀ j : Party G3, ∃ a, w.runs[j.val]? = some a ∧ a.party = j ∧ a.transcript = ⟨t3, pastOf T (stage n c j)⟩ ∧
    a.own = ownRun T (stage n c j) j ∧ a.result = none ∧ ∃ s k, walkFlows T (stage n c j) j = .send s k ∧
      a.wait = some k ∧ a.log.head? = some (s, s.body (ownAt T (stage n c j) j))
  tags : ∀ j : Party G3, ∀ m ≤ stage n c j, ∀ s k, walkFlows T m j = .send s k → j ∈ s.echo →
    (j, (⟨t3, pastOf T m⟩ : Transcript G3), (s.body (ownAt T m j)).entry) ∈ w.tags
  tables : w.tables = if n = 0 ∧ c = 0 then [] else [(rid3 T, T)]
  passed : w.committed = []
end MoulinMajority.Ablation.Game.Fit
