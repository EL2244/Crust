import LedgerRules.SortingFormGames
import LedgerRules.SortingCoreLimits
/-! What the sorting recursive design loses of Criterion. -/
namespace LedgerRules.SortingForm
open LedgerRules.ChainCircuits
local macro "dials" s:ident : tactic => `(tactic| obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := $s)
/-- LOST by the sorting recursive design: the soft game delegAll; both leak clauses; so Criterion -/
theorem lost (mde : Mode) (s : Sw) : ¬ Meets s.D mde .delegAll ∧ (∀ lax a b z calls, ¬ LedgerRules.Criterion s.D mde lax a b z calls) ∧
    ¬ PrivOn s.D mde (fun x => admBase s.decl x && Lost.quiet x) (leakBaseD s.decl) ∧
    ¬ PrivOn s.D mde (fun x => admPlus x && Lost.quiet x) (leakBasePlus s.decl) :=
  have r := games s.ok s.rows mde .reprove (by decide)
  ⟨Lost.deleg_of (nv s.ok) r (by dials s <;> cases mde <;> decide +kernel), Lost.not_criterion _ _ _ mde,
    Lost.pool_of r (by dials s <;> cases mde <;> decide +kernel), Lost.pool_of r (by dials s <;> cases mde <;> decide +kernel)⟩
end LedgerRules.SortingForm
#print axioms LedgerRules.SortingForm.lost
