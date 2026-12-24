import Sylvanite.Spec.Suite
import Sylvanite.Spec.Claims.Suite
import Sylvanite.Spec.Math.Numbers.Sizes
import Sylvanite.Spec.Math.Numbers.Table
import Sylvanite.Spec.Code.NumbersShape
/-! The columns of the tables in the documents, for the claims of lean/Challenge/Code.lean. -/
open Aeneas.Std
namespace Sylvanite.Claim
open Numbers Privacy Consts Suites Nizk

structure Column where
  /-- The sizes in SPEC 2.2. -/
  size : SizeRow
  /-- The constants of the privacy analysis, and the inputs and entries of the table of bounds. -/
  privacy : Privacy.Consts
  inputs : Inputs
  shown : Shown

noncomputable def _root_.Sylvanite.SuiteId.column : SuiteId → Column
  | .P192T => ⟨size_P192T, cP192T, inputs_P192T, shown_P192T⟩
  | .V192 => ⟨size_V192, cV192, inputs_V192, shown_V192⟩
  | .V192T => ⟨size_V192T, cV192T, inputs_V192T, shown_V192T⟩
  | .B192 => ⟨size_B192, cB192, inputs_B192, shown_B192⟩

/-- Every field of the Rust suite equals the constant in its row. -/
def _root_.Sylvanite.SuiteId.Same (s : SuiteId) : Prop := Impl.Numbers.Same s.rust s.C s.cl s.key

end Sylvanite.Claim
