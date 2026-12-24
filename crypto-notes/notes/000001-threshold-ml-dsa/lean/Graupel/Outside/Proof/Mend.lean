import Graupel.Outside.Statement.Claim
import Common.Hops.Proof.Eval
import Common.Tools.Prog
/-! A party's state with other blocks in what it keeps -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Function Common Common.Threshold Common.Hop
variable {E : Evaluator} (tb : Digest → Attempt → E.Block)

def keptWith (b : E.Block) (k : Kept E) : Kept E := { k with block := b }
def mendRun : Run E → Run E
  | .opened t rid view μ x kept => .opened t rid view μ x fun a => (kept a).map (keptWith (tb rid a))
  | .told t rid view live => .told t rid view fun a => (live a).map fun k => (keptWith (tb rid a) k.1, k.2)
  | y => y
def mendBatch (f : Attempt → E.Block) : Batch E → Batch E
  | .committed t kept => .committed t fun a => (kept a).map fun k => (keptWith (f a) k.1, k.2)
  | .ready t view x kept => .ready t view x fun a => (kept a).map (keptWith (f a))
  | .dropped => .dropped
def mend (s : State E) : State E := ⟨s.secrets, fun r => mendRun tb (s.run r), fun rid => (s.batch rid).map (mendBatch (tb rid))⟩
variable (s : State E) (r : ℕ)
@[simp] theorem mend_secrets : (mend tb s).secrets = s.secrets := rfl
theorem mend_run : (mend tb s).run r = mendRun tb (s.run r) := rfl
theorem mend_batch (rid) : (mend tb s).batch rid = (s.batch rid).map (mendBatch (tb rid)) := rfl
theorem mend_put (x : Run E) : mend tb (s.put r x) = (mend tb s).put r (mendRun tb x) := by
  simp only [mend, State.put]; congr 1; funext r'; by_cases e : r' = r
  · subst e; simp
  · simp [update_of_ne e]
theorem mend_store (rid) (x : Batch E) : mend tb (s.store rid x) = (mend tb s).store rid (mendBatch (tb rid) x) := by
  simp only [mend, State.store]; congr 1; funext r'; by_cases e : r' = rid
  · subst e; simp
  · simp [update_of_ne e]
theorem mend_alive (rid) : (mend tb s).Alive rid ↔ s.Alive rid := by
  simp only [State.Alive, mend_batch]
  rcases s.batch rid with _ | _ | _ | _ <;> simp [mendBatch]
/-- The batch that a run names. -/
def Run.rid? : Run E → Option Digest
  | .bound rid | .opened _ rid .. | .told _ rid .. => some rid
  | _ => none
theorem mend_congr {tb tb' : Digest → Attempt → E.Block} (h : ∀ rid, s.batch rid ≠ none → tb rid = tb' rid)
    (h' : ∀ r rid, Run.rid? (s.run r) = some rid → s.batch rid ≠ none) : mend tb s = mend tb' s := by
  simp only [mend]; congr 1
  · funext r
    have := h' r
    rcases e : s.run r with _ | _ | _ | _ | _ | _ <;> simp only [mendRun] <;> rw [e] at this <;>
      rw [h _ (this _ rfl)]
  · funext rid
    rcases e : s.batch rid with _ | b
    · rfl
    · rw [h rid (by simp [e])]
end Graupel.Outside
