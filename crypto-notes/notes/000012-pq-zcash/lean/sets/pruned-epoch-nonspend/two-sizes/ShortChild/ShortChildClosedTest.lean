import LedgerRules.ClosedConfiguration
import ShortChild.CompiledSideTests
import ShortChild.OmTestCompiled
/-! The closed test of V with the short child (4,096 rows, tag 0x332). -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits
variable (c : Cfg)
def childShort : ShortChildVerifier.Sh := ShortChildVerifier.pinned ((encW c.chid).l.map (·.toNat))
def HShort : Stm := ShortChildVerifier.stm c.childShort
def checkPShort (c0 ex : ByteArray) (p : Prog) (L : Lay) (g : Prog × Lay) (a : Adv) : Bool :=
  c.ok && ((parse ex).NI ≤ 13 && loads c0 (parse ex) 8192) && [c.ts, c.dQuad, c.m, c.K] = [1, 13, 8, 4096] &&
    c.cut.R.checkL c.cv [c.HShort] ex 8192 p L [g] && c.cut.R.fullL c.cv ex 8192 p [(c.HShort, g.1)] a
def checkCShort (c : Cfg) (c0 ex : ByteArray) (p : Prog) (L : Lay) (g : Prog × Lay) (a : Adv) (m : HiddenVerifierText.Map) (e : Prog × Lay) : Bool := let T := table (parse ex) 8192; let i := index T
  c.checkPShort c0 ex p L g a && ShortChildVerifier.checkAsk c.childShort T (parse ex).NB i.find (p.port.map (·.2)) m e.1 e.2 && (List.range 55).all (fun j => g.2.var (193 + j) = vr (m.c (193 + j))) && ShortChildVerifier.okAll c.childShort.chid && ShortPolyTest.omOk c.childShort
end CompiledCircuits.Cfg
