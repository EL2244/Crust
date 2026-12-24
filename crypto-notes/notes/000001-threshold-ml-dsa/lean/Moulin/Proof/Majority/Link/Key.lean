import Common.Hops.Statement.Layers
import Moulin.Engine.Reductions
import MoulinUnaided.Proof.Majority.Deal
noncomputable section
namespace Moulin.Engine.Maj.Keys
open Classical Finset
open _root_.Common (ofCoins Two Tab lazyT laws)
open _root_.Common (Layer Game Nothing Closed odds onBelow)
variable {G : Setup} {α β ι Q' : Type}

abbrev Arcs (G : Setup) := Party G → Option (Arc × Arc)
variable {I σ Q₀ : Type} {R₀ : Q₀ → Type}

def Mates (t : Task G) (j i : Party G) : Prop := j ∈ t.old ∧ i ∈ t.old ∧ i ≠ j

structure Below (I σ : Type) {Q₀ : Type} (R₀ : Q₀ → Type) where (init : M (I × σ)) (answer : (x : Q₀) → σ → M (R₀ x × σ))
instance : Fintype (Party G → Arc × Arc) := have : Finite (Arc × Arc) := inferInstance; .ofFinite _

variable (Λ : Game I R₀ α)

def below : Below I (Λ.σ × Tab Λ.V) R₀ :=
  ⟨ofLaw ((lazyT Λ.ν (Common.Hop.raise (Λ.first ())) fun _ => none).map fun r => (r.1.1, r.1.2, r.2)), fun x z => ofLaw (Λ.law x z)⟩
end Moulin.Engine.Maj.Keys
