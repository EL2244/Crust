import FaestRust.Types
import TfCore.Cipher
/-! The model of `OnceLock`, for a cell whose calls all give the same closure, which has no arguments. -/
open Aeneas Aeneas.Std Result

namespace std.sync.once_lock.OnceLock
def new (T : Type) : Result (OnceLock T) := ok ⟨⟩
def get_or_init {T F : Type} (inst : core.ops.function.FnOnce F Unit T) (_ : OnceLock T) (f : F) : Result T :=
  inst.call_once f ()
end std.sync.once_lock.OnceLock

/-- No translated call reaches this one. -/
def faest.vole.Correlation.Insts.CoreOpsDropDrop.drop (c : faest.vole.Correlation) : Result faest.vole.Correlation := ok c

/-- The model of the guard does not call this one. -/
def faest.keys.SecretKey.Insts.Tf_coreGuardSpare.clear_spare (k : faest.keys.SecretKey) : Result faest.keys.SecretKey := ok k
