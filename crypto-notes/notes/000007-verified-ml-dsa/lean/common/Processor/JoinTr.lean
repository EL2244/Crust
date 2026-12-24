import Processor.JoinDef
import Processor.TrFacts
import Game.BytesFacts
import Lang.Erase
/-! Transducers that lose no reveal or reply. -/
namespace MlDsa.Processor
open Lang

/-- T turns t into u, and no reveal or reply is lost. -/
def Tracks (T : Tr) (t u : Events) : Prop := (T.feed t).1 = u ∧ noLeak u = noLeak t
end MlDsa.Processor
