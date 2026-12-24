import Sylvanite.Spec.Suite
import Sylvanite.Gen.Reduce.Consts
import Sylvanite.Proof.Math.Cost.SampGaussSuites
/-! The constants of code/reduce are those that the Gaussian's check covers. -/
open Aeneas Aeneas.Std sylvanite_reduce

namespace Sylvanite.SuiteId

private abbrev size {n} (_ : Array U64 n) : Usize := n
/-- The length of the table `gauss`. -/
@[reducible] protected def gaussN : SuiteId → Usize
  | .P192T => size consts.GAUSS_P192T | .V192 => size consts.GAUSS_V192 | .V192T => size consts.GAUSS_V192T | .B192 => size consts.GAUSS_B192
/-- The table of the Gaussian sampler in code/reduce. -/
@[reducible] protected def gauss : (s : SuiteId) → Array U64 s.gaussN
  | .P192T => consts.GAUSS_P192T | .V192 => consts.GAUSS_V192 | .V192T => consts.GAUSS_V192T | .B192 => consts.GAUSS_B192
@[reducible] protected def gaussBits : SuiteId → U32
  | .P192T => consts.GAUSS_B_P192T | .V192 => consts.GAUSS_B_V192 | .V192T => consts.GAUSS_B_V192T | .B192 => consts.GAUSS_B_B192

protected theorem gauss_eq (s : SuiteId) : s.gauss.val.map (·.val) = s.gaussC ∧ s.gaussBits.val = s.gaussB := by
  cases s <;> decide +kernel

end Sylvanite.SuiteId
