import Sylvanite.Proof.Impl.ApiLenCode
import Sylvanite.Gen.Suites
import Sylvanite.Spec.Tokens.Wire
/-! The table of token types agrees with the lengths that the API enforces. -/
open Aeneas Aeneas.Std sylvanite_core
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Api

/-- The token type of a suite. -/
def plainKind (s : params.Suite) : Kind :=
  ⟨0x5300 + s.id.val, s.n_main.val, s.tau.val = 2, params.REF_LEN.val, (sizesN s).maxPk, (sizesN s).minReq,
    (sizesN s).maxReq, (sizesN s).resp⟩

set_option maxRecDepth 4000 in
theorem kinds_api : kinds = [suites.V192, suites.V192T, suites.B192].map plainKind := by decide +kernel

end Sylvanite.Impl.Tok
