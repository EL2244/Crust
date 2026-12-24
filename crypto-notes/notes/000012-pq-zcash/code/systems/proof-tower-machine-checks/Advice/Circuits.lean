import Advice.Common
import Advice.WalletParts
/-! Advice for the circuits of V and S: the operations come from Lean's statements, and their layout from the files adv.V and adv.S of the circuits' compiler. -/
namespace Advice.Circuits
open CompiledCircuits Advice.WalletParts
def advice (c : Cfg) (_m : ByteArray) (dir : System.FilePath) : IO CircuitAd := do
  let v := (circuitV c).advice (← readAdv dir "V")
  let s := (circuitS c).advice (← readAdv dir "S")
  let (p, L) := v.headD noProg
  let (p', L') := s.headD noProg
  pure { p, L, p', L', gh := v.tail.headD noProg, gs := s.tail, x := advOf v, x' := advOf s }
end Advice.Circuits
