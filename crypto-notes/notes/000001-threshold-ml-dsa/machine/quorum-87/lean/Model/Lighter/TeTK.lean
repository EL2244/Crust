import Model.Lighter.TeTC
import Model.Lighter.Rows
/-! The check for the tail on row87. -/
namespace Lighter.TeT
theorem chk87 : chk row87.F row87.A.reverse 78580175845511725056 16291530649 752667543885512406722385432265 752667543885510300333551157365 5947838226623498914017 5947838226623331115350 = true := by decide +kernel
end Lighter.TeT
