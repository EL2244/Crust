import LedgerRules.PayHiddenChildCheck
import ListChild.ChildSideTestsCompiled
import ListChild.OmTestCompiled
import ListChild.ChildRowsPassChecks
/-! The closed test of hv with the service child on the bytes (as Cfg.checkQ). -/
namespace CompiledCircuits.Cfg
def serj (c : Cfg) : HiddenChildVerifier.Sh := HiddenChildVerifier.pinned ((LedgerRules.ChainCircuits.encW c.chid).l.map (·.toNat))
def checkJ (c : Cfg) (R : Rel LedgerRules.ChainCircuits.Ck) (b : ByteArray) (cap j : Nat) (p : Prog) (L : Lay) (g : Prog × Lay) (m : HiddenVerifierText.Map) (e : Prog × Lay) : Bool := let T := tableC b
  R.checkCL c.cv [HiddenChildVerifier.stm c.serj] b cap j false p L [g] && decide (c.cv LedgerRules.ChainCircuits.Jn.tj = LedgerRules.ChainCircuits.encW LedgerRules.ChainCircuits.ChildRowRelation.KA0) && HiddenChildVerifier.checkAsk c.serj T cap (index T).find ((p.port.map (·.2)).drop 4) m e.1 e.2 &&
    (List.range 55).all (fun j => g.2.var (193 + j) = vr (m.c (193 + j))) && HiddenChildVerifier.okAll c.serj.chid && BinaryPolyTest.omOk c.serj
end CompiledCircuits.Cfg
