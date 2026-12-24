import OnProgram.Entry
import Lang.Types
import Lang.Cost
/-! The static checks of the program, by evaluation. -/
namespace MlDsa.OnProgram

theorem cases_entry {P : Signer.Entry → Prop} (h : P .keygen ∧ P (.sign false false) ∧ P (.sign false true) ∧ P (.sign true false) ∧
    P (.sign true true)) : ∀ e, P e
  | .keygen => h.1
  | .sign false false => h.2.1
  | .sign false true => h.2.2.1
  | .sign true false => h.2.2.2.1
  | .sign true true => h.2.2.2.2
theorem checked : ∀ e, (entry e).entryChecked = true := cases_entry (by decide +kernel)
theorem cost : ∀ e, (entry e).cost.any (· ≤ 2 ^ 17) = true := cases_entry (by decide +kernel)
theorem four : ∀ e, (entry e).head.params.length = 4 := cases_entry (by decide +kernel)
theorem entry_mem : ∀ e, entry e ∈ entries := cases_entry (by simp [entry, entries])
end MlDsa.OnProgram
