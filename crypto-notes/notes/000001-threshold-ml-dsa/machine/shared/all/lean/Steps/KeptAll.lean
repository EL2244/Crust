import Steps.Kept
/-! The statements on a binary put together, and calls with named results. -/
namespace Threshold.Processor
open Lang

variable {ε : Type} (B : Binary ε) (code : ε → Proc) (bare : ε → Prop) (F : ε → Place → List Nat → Tr)
/-- As HoldsAll. -/
def EndsAll : Prop := EndsInPlace B code bare F ∧ EndsSteady B code bare ∧ (∃ H : Caller ε, H.Ok B code) ∧ Served B code
/-- As Ran. -/
def Ended (e : ε) (ins : List Bytes) (Q : Events → Prop) : Prop :=
  ∀ P junk s O, let c := B.call code e P ins junk false
    c.Ready s ins → ∃ u, B.Ends code e P ins junk false O s u ∧ Q (noLeak u) ∧ u.getLast? = some (.leak c.swept)

end Threshold.Processor
