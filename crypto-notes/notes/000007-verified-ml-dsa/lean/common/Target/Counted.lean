import Target.Swap
import Target.Still
/-! Queries of the solvers of the standard form, and uses of the table of SampleInBall by the solvers that they run. -/
namespace MlDsa.Target
open Quant
def Counted (T : Turn) (q : Nat) (B : Red) : Prop := Calls T q B ∧ Reads q B
def CountedQ (U : QRed → Solver) (q : Nat) (B : QRed) : Prop := CallsQ U q B ∧ ReadsQ q B
end MlDsa.Target
