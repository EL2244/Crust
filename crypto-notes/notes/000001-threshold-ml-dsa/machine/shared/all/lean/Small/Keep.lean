import Small.Stmt
/-! MoulinBinary/Keep on the small machine. -/
namespace Small
open Threshold Threshold.Processor
open Lang

variable {ε : Type} (B : Binary ε) (code : ε → Proc)
def Binary.kept (e : ε) (P : Place) (ins : List Bytes) (junk : State → State) (ideal : Bool) (O : Oracle) (s : State) : Events :=
  settle (ins.getD 0 [], ins.getD 1 []) ((B.call code e P ins (fun _ => true) junk ideal).events O s)
/-- Flags of a comparison of zeros; free registers zero (but for the return address), the others as at the call; stack and workspace zero. -/
def Call.swept (c : Call) : List Nat :=
  0 :: 0 :: ((List.range 64).map fun r => if r = c.T.sp then c.top + c.over else if r ∈ c.T.free ∧ r ≠ 30 then 0 else rd c.P.regs r) ++
    .replicate (c.I.stack + c.work) 0
/-- As Implements, Real and Wipes. The entries in bare are called on empty stores. -/
def InPlace (bare : ε → Prop) (F : ε → Place → List Nat → Tr) : Prop :=
  ∃ G, ∀ e P ins junk s O, let c := B.call code e P ins (fun _ => true) junk true
    c.Ready s ins → (bare e → ins.take 2 = [[], []]) →
    (Ev.fault ∉ trace O (code e) ins → let u := B.kept code e P ins junk true O s
      noLeak u = marks O (code e) ins ∧ u = ((F e P c.lens).feed (trace O (code e) ins)).1) ∧
    (Ev.fault ∉ trace keccakOracle (code e) ins → let u := B.kept code e P ins junk false O s
      u = replace G (B.kept code e P ins junk true keccakOracle s) ∧ u.getLast? = some (.leak c.swept))

end Small
