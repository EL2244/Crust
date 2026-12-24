import Small.Clean
/-! The statements on a shipped binary, put together. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang

/-- B carries out the program, and admissible shells exist. -/
def Carries {ε : Type} (B : Binary ε) (code : ε → Proc) (F : ε → Place → Tr) : Prop :=
  Implements B code F ∧ Real B code ∧ Wipes B code ∧ ∃ H : Shell ε, H.Ok B code
end Small
