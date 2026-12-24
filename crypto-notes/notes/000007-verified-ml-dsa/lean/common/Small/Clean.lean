import Small.Stmt
/-! What a call leaves behind. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang

/-- Flags of a comparison of zeros; free registers zero (but for the return address), the others as at the call; stack and workspace
zero. -/
def Call.clean (c : Call) : List Nat :=
  0 :: 0 :: ((List.range 64).map fun r => if r = c.T.sp then c.top + c.over else if r ∈ c.T.free ∧ r ≠ 30 then 0 else rd c.P.regs r) ++
    .replicate (c.I.stack + c.work) 0
/-- Each call of the code that runs ends in this state. -/
def Wipes {ε : Type} (B : Binary ε) (code : ε → Proc) : Prop :=
  ∀ e P ins junk s O, let c := B.call code e P ins junk false
    c.Ready s ins → Ev.fault ∉ trace keccakOracle (code e) ins → (c.events O s).getLast? = some (.leak c.clean)

end Small
