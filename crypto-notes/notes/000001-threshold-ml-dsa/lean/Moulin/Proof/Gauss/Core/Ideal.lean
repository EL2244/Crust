import Common.Hops.Game
import Common.Laws
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
noncomputable section
namespace Shared.Gauss.Core
open Classical Finset Function Common
abbrev Cover := Bytes → Option Out

def upper {α : Type} (p : P α) : Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) α := p.via fun y => call (Sum.inl y)

end Shared.Gauss.Core
