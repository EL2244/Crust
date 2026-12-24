import LedgerRules.WholeCircuitCheck
import LedgerRules.HiddenChildClosedTest
/-! The closed test of pay with its hidden child on the compiled circuit of the recursive back end. -/
namespace CompiledCircuits.Cfg
/-- R: any relation whose ports go to the child -/
def checkQ (c : Cfg) (R : Rel LedgerRules.ChainCircuits.Ck) (b : ByteArray) (cap j : Nat) (p : Prog) (L : Lay) (g : Prog × Lay) (m : HiddenVerifierText.Map) (e : Prog × Lay) : Bool := let T := tableC b
  c.ok && [c.ts, c.dQuad, c.m, c.K] = [1, 13, 8, 16384] && R.checkCL c.cv [c.H] b cap j false p L [g] && HiddenChild.checkAsk c.child T cap (index T).find ((p.port.map (·.2)).drop 4) m e.1 e.2 &&
    (List.range 55).all (fun j => g.2.var (193 + j) = vr (m.c (193 + j))) && HiddenChild.okAll c.child.chid && CompiledPolyTest.omOk c.child
def checkR (c : Cfg) := c.checkQ c.cut.R
end CompiledCircuits.Cfg
