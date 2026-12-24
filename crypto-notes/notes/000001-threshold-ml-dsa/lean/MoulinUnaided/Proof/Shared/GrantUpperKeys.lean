import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.Inner
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Whole.Pairwise.Hosts
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical
variable {G : Moulin.Engine.Setup} {T : Kinds} {α E I Q₀ : Type} {R₀ : Q₀ → Type} {N : Hosts G} {B : Net G T I R₀}

def Fine (u : Up B N) : Low B N → Prop | .go x .. => ∃ e, u = .go x e | .ora q => B.free q | _ => True
def Up.notes (up : B.Q → List E) : Up B N → List E | .go x _ => up x | _ => []
end MoulinUnaided.Whole.Pairwise.OnHosts
