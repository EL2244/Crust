import Sylvanite.Spec.Code.ApiLen
/-! The verdict on code/core/src/api.rs. The statements are in Spec/Code/ApiDefs.lean. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Api
open Suites Nizk Consts

/-- What holds of one suite. `z` is its column of the table of sizes in SPEC 2.2. -/
def Verdict (s : params.Suite) (z : SizeRow) : Prop :=
  Refines s (sizesN s) ∧ Covers (sizesN s) z ∧ ApiCorrect s.id ∧ Total s.id

end Sylvanite.Impl.Api
