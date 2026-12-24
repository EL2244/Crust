import Processor.Stmt
/-! Shells that serve some lengths only. -/
namespace MlDsa.Processor
open Lang

/-- A shell that sets up the calls whose lengths meet p is part of a shell that is admissible. -/
def Extends {ε : Type} (code : ε → Proc) (B : Binary ε) : Prop :=
  ∀ (H : Shell ε) (p : ε → List Nat → Prop),
    (∀ e ins, p e (ins.map (·.length)) → (∀ b ∈ ins, ∀ x ∈ b, x < 256) → (H.call B code e ins).Ready (H.start e ins) ins) →
    ∃ H' : Shell ε, H'.Ok B code ∧ ∀ e ins, p e (ins.map (·.length)) → H'.call B code e ins = H.call B code e ins ∧ H'.start e ins = H.start e ins

end MlDsa.Processor
