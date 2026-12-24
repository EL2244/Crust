import Processor.Stmt
/-! Calls whose store stays in memory. A commit does nothing and succeeds. -/
namespace Threshold.Processor
open Lang

variable {ε : Type} (B : Binary ε) (code : ε → Proc)
noncomputable def Binary.kept (e : ε) (P : Place) (ins : List Bytes) (junk : State → State) (ideal : Bool) (O : Oracle) (s : State) : Events :=
  settle (ins.getD 0 [], ins.getD 1 []) ((B.call code e P ins junk ideal).events O s)
/-- Flags of a comparison of two zeros; free registers zero (but for the return address), the others as at the call; stack and workspace zero. -/
def Call.swept (c : Call) : List Nat :=
  (c.T.seen.map fun r => if r = c.T.sp then c.top + c.over else if r ∈ c.T.equal then 1 else
    if r ∈ c.T.free ∧ c.T.link ≠ some r then 0 else (c.P.regs r).toNat) ++ .replicate (c.I.stack + c.work) 0
/-- For all places, contents of registers and memory, inputs and oracles, if the program does not fault: with the hash functions as
oracles, the machine stops without a fault, with the reveals, commits and replies of the program, and the transducer F computes all that
shows from the leakage of the program; with its own code for them, it has the events of the run under Keccak, with leakage G that depends on
addresses and lengths in the place of each call, and ends swept. The entries in bare are called on empty stores. -/
def InPlace (bare : ε → Prop) (F : ε → Place → List Nat → Tr) : Prop :=
  ∃ G, ∀ e P ins junk s O, let c := B.call code e P ins junk true
    c.Ready s ins → (bare e → ins.take 2 = [[], []]) →
    (Ev.fault ∉ trace O (code e) ins → let u := B.kept code e P ins junk true O s
      noLeak u = marks O (code e) ins ∧ u = ((F e P c.lens).feed (trace O (code e) ins)).1) ∧
    (Ev.fault ∉ trace keccakOracle (code e) ins → let u := B.kept code e P ins junk false O s
      u = replace G (B.kept code e P ins junk true keccakOracle s) ∧ u.getLast? = some (.leak c.swept))

end Threshold.Processor
