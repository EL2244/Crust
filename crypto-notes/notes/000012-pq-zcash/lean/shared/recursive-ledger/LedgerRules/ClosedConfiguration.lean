import LedgerRules.LeafRelations
import LedgerRules.CompletenessTest
import LedgerRules.HiddenChildVerifier
import LedgerRules.SigEncoding
import LedgerRules.SigBytesLayout
import LedgerRules.SigWordsLayout
import LedgerRules.ConfigurationDials
import LedgerRules.HistoryBehindPort
import LedgerRules.LoadedCircuitFile
/-! The closed statement: a configuration names every dial, slot and the signer; nothing else is free. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits
inductive Ln | leaf | v | s deriving DecidableEq, Repr
namespace Cfg
variable (c : Cfg)
def cutP (P : Par) := cutQuad P (c.two == 1) (c.ts == 1) c.dQuad c.m c.K
def cut := c.cutP c.P
def Su : ChainSigSet.Set := ChainSigSet.Set.of realC (encW c.chid) ChainSigSet.std
def Sb : WordSigSet.Set := WordSigSet.Set.of realC (encW c.chid) WordSigSet.std
def G : Stm := if c.sc = 1 then ByteSigSet.stm (ByteSigSet.Set.of realC ByteSigSet.std) else if c.sc = 2 then ChainSigSet.stm c.Su else if c.sc = 3 then WordSigSet.stm c.Sb else SignatureRow.stm
/-- the fixed child and its verifier -/
def child : HiddenChild.Sh := HiddenChild.pinned ((encW c.chid).l.map (·.toNat))
def H : Stm := HiddenChild.stm c.child
def cv (t : Nat) : Leaf.Dg := if c.ts = 1 ∧ 64 ≤ t ∧ t ≤ 68 then (if t = mid then cvK c.nt c.chid DomainTagNumber.nf else Leaf.Z) else cvK c.nt c.chid t
def RP (P : Par) : Ln → Rel Ck | .leaf => leafR P (c.HsP P) c.Au | .v => vR P (c.HsP P) | .s => sR P c.Au
def R : Ln → Rel Ck := c.RP c.P
/-- The check of the circuit file c0 and its expanded form ex: same rows, sound, complete, no row beyond the instances that Lf.Cell reads; p, L, gs, a are advice -/
def check (f : Ln) (c0 ex : ByteArray) (p : Prog) (L : Lay) (gs : List (Prog × Lay)) (a : Adv) : Bool :=
  c.ok && ((parse ex).NI ≤ 13 && loads c0 (parse ex) 8192) && gs.length = (if f = .v then 0 else max c.r 1) &&
    (c.R f).checkG c.cv c.G ex 8192 p L gs && (c.R f).full c.cv c.G ex 8192 p (gs.map (·.1)) a
/-- the same for the lane with ports, with the child's verifier: depth 13, 8 ports, 16,384 rows -/
def checkP (c0 ex : ByteArray) (p : Prog) (L : Lay) (g : Prog × Lay) (a : Adv) : Bool :=
  c.ok && ((parse ex).NI ≤ 13 && loads c0 (parse ex) 8192) && [c.ts, c.dQuad, c.m, c.K] = [1, 13, 8, 16384] &&
    c.cut.R.checkL c.cv [c.H] ex 8192 p L [g] && c.cut.R.fullL c.cv ex 8192 p [(c.H, g.1)] a
end Cfg
end CompiledCircuits
