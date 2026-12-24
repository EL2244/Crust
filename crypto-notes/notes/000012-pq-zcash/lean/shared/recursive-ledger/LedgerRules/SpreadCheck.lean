import LedgerRules.ClosedConfiguration
import LedgerRules.SpreadQuorum
/-! The S file of the spread quorum under the closed test. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits
def sRS (P : Par) (r d : Nat) : Rel Ck := relOf P .sin (.blank P (spreadAu P.C r d)) (fun A i => SS A P r d 1 i.1 i.2) (fun A i => itemS A i.1)
  fun A i => SIn.ports A P (spreadAu P.C r d) i
def Cfg.checkS (c : Cfg) (c0 ex : ByteArray) (p : Prog) (L : Lay) (gs : List (Prog × Lay)) (a : Adv) : Bool :=
  c.ok && ((parse ex).NI ≤ 13 && loads c0 (parse ex) 8192) && gs.length = c.r && 0 < c.r &&
    (sRS c.P c.r c.d).checkG c.cv c.G ex 8192 p L gs && (sRS c.P c.r c.d).full c.cv c.G ex 8192 p (gs.map (·.1)) a
end CompiledCircuits
