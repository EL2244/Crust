import OnBinary.End
import Signer.Run
/-! The erased run that the reductions contain: it is the run with a clock, and its work and queries are bounded. -/
namespace MlDsa.Lang
/-- The run with a clock, with the effects of the erased run and a clock that does nothing. -/
def unclocked (g : Head) (c : Stmt) (s : St) : K St := timed K.ask K.leak (fun _ => K.mark) (fun _ => pure ()) (fun _ => .done) g c s
theorem loopT_eq (f : Nat → St → K St) (n k : Nat) (s : St) : loopT (fun _ => pure ()) f n k s = loop' f n k s := by
  induction n generalizing k s with
  | zero => rfl
  | succ n ih => funext κ; show f k s (fun t => loopT _ f n (k + 1) t κ) = f k s fun t => loop' f n (k + 1) t κ; simp only [ih]
theorem unclocked_eq (g : Head) (c : Stmt) : unclocked g c = exec' c := by
  unfold unclocked
  induction c generalizing g with
  | seq a b iha ihb => funext s; simp only [timed, exec', iha, ← ihb g]
  | ite c a b iha ihb => funext s; simp only [timed, exec', ← iha g, ← ihb g]; rfl
  | «for» i lo hi b ih => funext s; simp only [timed, exec', ← ih g, loopT_eq]; rfl
  | call h b res x args arrs ih => funext s; simp only [timed, exec', ← ih h]; rfl
  | _ => rfl
end MlDsa.Lang

namespace MlDsa.OnBinary
open Lang Processor
open OnProgram (entry)
theorem steps_opened : OnProgram.entries.all (fun p => (opened p).steps.any (· ≤ 2 ^ 39)) = true := by decide +kernel
theorem erasedCost (e : Signer.Entry) : let p := opened (entry e)
    unclocked p.head p.body = exec' p.body ∧ Quick (2 ^ 39) p ∧
      ∀ inp msg priv coins, (eraseEntry p inp msg priv coins).Asks (2 ^ 17) := by
  have a := List.all_eq_true.1 steps_opened _ (OnProgram.entry_mem e)
  have F := Signer.Join.fine_opened OnProgram.fine
  obtain ⟨n, c, l⟩ := (Option.any_eq_true ..).1 (F.cost e)
  exact ⟨unclocked_eq .., fun O ins h6 hi => ⟨Proc.work_le a O ins h6 hi, Proc.erasedWork_le a O ins h6 hi⟩,
    fun _ _ _ _ => (eraseEntry_asks (F.four e) c ..).mono (Nat.le_trans (of_decide_eq_true l) (by decide))⟩
end MlDsa.OnBinary
