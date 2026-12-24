import Sylvanite.Spec.Code.Final.ApiCalls
import Sylvanite.Spec.Code.Final.SpecVals
import Sylvanite.Spec.Code.HashInst
import Sylvanite.Spec.Code.Api
import Sylvanite.Spec.Math.Protocol.WireTheorems
/-! The claim `ApiRefines`: the functions of api.rs for suite `id` refine a scheme `S`, with the leakage `noAttempt`. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Code
open Final Bridge Hash Nizk Consts Suites

/-- The functions of api.rs for suite `id` show what the calls of `S` show, never crash, and report
InvalidInput from Blind exactly when `S` makes no attempt. -/
def ApiRefines (id : U8) (S : Scheme Bytes (RB Bytes Block) ℕ) : Prop :=
  ∀ twice, Nonempty (((apiCalls id twice).scheme S).Refines (S.mapLeak noAttempt) hashFn)

end Sylvanite.Impl.Code
