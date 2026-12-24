import Advice.Common
import Advice.ChildMap
import LedgerRules.WideSigner
import LedgerRules.SpreadCheck
import LedgerRules.EightWordTest
/-! The circuits of the graded tower and the seal, and their advice. Nothing here is trusted. -/
namespace Advice.GradedParts
open CompiledCircuits LedgerRules.ChainCircuits Advice.WalletParts

/-- V in the eight-word form, which shows its anchor -/
def circuitWide (c : Cfg) : Circuit := let v := circuitV c; let n := 4 + 8 * c.m
  { v with parts := { mainV c c.cut.RQ with fixed := (List.range 4).map fun i => (n + i, 176 + i) } :: v.parts.tail }
/-- S with the wide signer and the spread rule -/
def circuitSpread (c : Cfg) : Circuit := let S := c.Sb
  signed c (sRS c.P c.r c.d) (spreadAu c.P.C c.r c.d) c.G ((WordSigSet.named S).map (·.1)) S.k (3 * S.a + 3) (9 * S.d + 2) S.hs.reverse (1 + 3 * S.v + 3 * ·)

def advice (c : Cfg) (dir : System.FilePath) (wide := false) : IO CircuitAd := do
  let v := (if wide then circuitWide c else circuitV c).advice (← readAdv dir "V")
  let s := (circuitSpread c).advice (← readAdv dir "S")
  let (p, L) := v.headD noProg
  let (p', L') := s.headD noProg
  pure { p, L, p', L', gh := v.tail.headD noProg, gs := s.tail, x := advOf (if wide then v ++ [(anP, anL)] else v), x' := advOf s }
end Advice.GradedParts
