import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Spec.Code.ApiLen
import Sylvanite.Proof.Impl.ApiLenLink
import Sylvanite.Proof.Impl.Verified
import Sylvanite.Proof.Math.Numbers.Sizes
/-! The length bounds and the constants of the API, for the suites. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Api
open Suites Consts

deriving instance DecidableEq for Sizes

variable {cx : params_ctx.Ctx}

set_option maxRecDepth 4000 in
theorem covers_P192T : Covers (sizesN suites.P192T) size_P192T := by decide +kernel

set_option maxRecDepth 4000 in
theorem covers_V192 : Covers (sizesN suites.V192) size_V192 := by decide +kernel

set_option maxRecDepth 4000 in
theorem covers_V192T : Covers (sizesN suites.V192T) size_V192T := by decide +kernel

set_option maxRecDepth 4000 in
protected theorem _root_.Sylvanite.SuiteId.lengths (s : SuiteId) (a : params_ctx.Ctx.new s.rust = .ok cx) :
    cx.s = s.rust ∧ Lengths cx (sizesN s.rust) ∧ Shape cx (sizesN s.rust) :=
  lengths_shape s.verified s.new (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)
    (by cases s <;> first
      | rw [show suites.P192T.id = 2#u8 by decide +kernel]; rfl | rw [show suites.V192.id = 3#u8 by decide +kernel]; rfl
      | rw [show suites.V192T.id = 4#u8 by decide +kernel]; rfl | rw [show suites.B192.id = 5#u8 by decide +kernel]; rfl)
    (by cases s <;> decide +kernel) a

set_option maxRecDepth 4000 in
theorem covers_B192 : Covers (sizesN suites.B192) size_B192 := by decide +kernel

end Sylvanite.Impl.Api
