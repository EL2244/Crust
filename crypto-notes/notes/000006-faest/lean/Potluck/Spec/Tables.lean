import Potluck.Spec.TightTests
import Potluck.Spec.Marked
import Faest.Spec.Tables.All
/-! # The two further hypotheses on the tables. The proposition is proved in `Potluck/Tables.lean`. -/
namespace Faest

/-- The tables regenerated from App. B of the specification, which have `TablesOK` by `RegenTablesOK`, also meet these. -/
def RegenTablesInjectiveIrreducible : Prop := ∀ (s : ParamSet) (skWithX : Bool),
  (faest s s.regenTables skWithX).WtreeInjective ∧ (faest s s.regenTables skWithX).ModuliIrreducible

end Faest
