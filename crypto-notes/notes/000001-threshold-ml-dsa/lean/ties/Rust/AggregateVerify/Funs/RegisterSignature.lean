-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::register::signature::ONE_BLOCK_M_PRIME]
    Source: 'aggregate/verify/src/register/signature.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.register.signature.ONE_BLOCK_M_PRIME : Std.Usize := 71#usize

/-- [aggregate_verify::register::signature::stream_cap]:
    Source: 'aggregate/verify/src/register/signature.rs' -/
def _root_.aggregate_verify.register.signature.stream_cap
  (m_prime_len : Std.Usize) : Result Std.Usize := do
  if m_prime_len <= register.signature.ONE_BLOCK_M_PRIME
  then ok 264#usize
  else ok 136#usize

/-- [aggregate_verify::register::signature::SIG_BYTES]
    Source: 'aggregate/verify/src/register/signature.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.register.signature.SIG_BYTES : Std.Usize := 3309#usize

end aggregate_verify
