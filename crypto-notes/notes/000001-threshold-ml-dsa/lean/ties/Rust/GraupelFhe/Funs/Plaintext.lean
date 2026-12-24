-- Written by code/translate.sh from the crate graupel-fhe. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelFhe.Types
import Rust.GraupelFhe.Funs.Kernel
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_fhe

/-- [graupel_fhe::plaintext::ROWS]
    Source: 'graupel/fhe/src/plaintext.rs' -/
@[global_simps, irreducible] def _root_.graupel_fhe.plaintext.ROWS : Std.Usize := 240#usize

/-- [graupel_fhe::plaintext::DEGREE]
    Source: 'graupel/fhe/src/plaintext.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.plaintext.DEGREE : Result Std.Usize := plaintext.ROWS * kernel.ROW

/-- [graupel_fhe::plaintext::PART]
    Source: 'graupel/fhe/src/plaintext.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.plaintext.PART : Result Std.Usize := do
  let i ← plaintext.DEGREE
  i / 4#usize

/-- [graupel_fhe::plaintext::P]
    Source: 'graupel/fhe/src/plaintext.rs' -/
@[global_simps, irreducible] def _root_.graupel_fhe.plaintext.P : Std.U64 := 769#u64

/-- [graupel_fhe::plaintext::P4]
    Source: 'graupel/fhe/src/plaintext.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.plaintext.P4 : Result Std.U64 := do
  let i ← plaintext.P * plaintext.P
  let i1 ← i * plaintext.P
  i1 * plaintext.P

end graupel_fhe
