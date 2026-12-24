import Common.Laws
import Moulin.Proof.Majority.Member
noncomputable section
namespace Moulin.Engine.Maj
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β : Type}

def Flow.after : Flow G β → List (Got G) → Flow G β
  | .fly _ k, r :: l => (k r).after l
  | p, _ => p

end Moulin.Engine.Maj
