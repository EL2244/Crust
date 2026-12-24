import LedgerRules.ClosedConfiguration
import LedgerRules.VerifierSideTests
import LedgerRules.OmCompiledTest
/-! The closed test of V with its hidden child: the whole text and the cut form on one file. -/
namespace CompiledCircuits.Cfg
/-- checkP; the events and the arithmetic on the same rows; both texts read the same statement words; the schedule of the events; the table of weights; m, e are advice -/
def checkC (c : Cfg) (c0 ex : ByteArray) (p : Prog) (L : Lay) (g : Prog × Lay) (a : Adv) (m : HiddenVerifierText.Map) (e : Prog × Lay) : Bool := let T := table (parse ex) 8192; let i := index T
  c.checkP c0 ex p L g a && HiddenChild.checkAsk c.child T (parse ex).NB i.find (p.port.map (·.2)) m e.1 e.2 && (List.range 55).all (fun j => g.2.var (193 + j) = vr (m.c (193 + j))) && HiddenChild.okAll c.child.chid && CompiledPolyTest.omOk c.child
end CompiledCircuits.Cfg
