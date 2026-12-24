import Potluck.Spec.Tables
import Potluck.BlackBox.PredTables
import Potluck.Tight.Moduli
namespace Faest

theorem regenTablesInjectiveIrreducible : RegenTablesInjectiveIrreducible :=
  fun s b => ⟨regenTables_wtree s b, regenTables_irred s b⟩

end Faest
