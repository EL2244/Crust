import Advice.Common
import Advice.ChildMap
/-! Advice for the history proof's verifier inside V, read off the layout of that part of the circuit. -/
namespace Advice.Child
open CompiledCircuits
def advice (c : Cfg) (_m : ByteArray) (_dir : System.FilePath) (d : CircuitAd) : IO ChildAd :=
  let m := ChildMap.map c d.gh
  pure ⟨m, ChildMap.arithmetic c d.gh m⟩
end Advice.Child
