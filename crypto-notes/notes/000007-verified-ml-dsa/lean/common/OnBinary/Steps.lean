import OnBinary.Stmt
import Lang.Types
import OnProgram.Entry
/-! The entries pass the type check. -/
namespace MlDsa.OnBinary
open Lang
theorem checked : OnProgram.entries.all (·.entryChecked) = true := by decide +kernel
end MlDsa.OnBinary
