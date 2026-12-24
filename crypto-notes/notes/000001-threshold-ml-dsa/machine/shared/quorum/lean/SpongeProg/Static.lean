import SpongeProg.Code
import MoulinProg.Static
/-! The entries with the hash function of ML-KEM on oracles, and their static checks. -/
namespace Threshold.JCode.Ora
open Threshold.Lang
open KCode.Ora (asking)

def entry : Moulin.Entry → Lang.Proc
  | .make => j_makee | .keygen => j_keygene | .batch => j_batche | .leave => j_leavee | .join => j_joine | .first => j_firste
  | e => JCode.entry e
theorem asking_entry (e : Moulin.Entry) : asking (JCode.entry e) = entry e := by cases e <;> kernel_rfl
def fine (p : Proc) : Bool := p.entryChecked && Moulin.noPatch true p.body && !(p.head.env true).arr 0 && p.cost.any (· < 2 ^ 31)
theorem changed : [j_makee, j_keygene, j_batche, j_leavee, j_joine, j_firste].all fine = true := by decide +kernel
theorem entry_fine (e : Moulin.Entry) : fine (entry e) = true := by
  have old : fine (JCode.entry e) = true := by
    obtain ⟨n, a, b⟩ := JPf.entry_cost e
    simp only [fine, JPf.entry_checked, JPf.entry_bare, JPf.entry_pub, b, Option.any_some, a, decide_true, Bool.not_false, Bool.and_self]
  have new := List.all_eq_true.1 changed
  cases e
  iterate 6 exact new _ (by simp only [entry, List.mem_cons, true_or, or_true])
  all_goals exact old
theorem entry_fits (e : Moulin.Entry) (a b c d f g : Nat) : (entry e).head.fits 0 [a, b, c, d, f, g] = true := by cases e <;> rfl
end Threshold.JCode.Ora
