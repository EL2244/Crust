import MoulinUnaided.Whole.Pairwise.Layer
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset
open scoped ENNReal
variable {G : Setup} {T : Kinds} {α β : Type}

abbrev Net.Q₀ {I Q : Type} {R : Q → Type} (_ : Net G T I R) := Q
abbrev Net.R₀ {I Q : Type} {R : Q → Type} (_ : Net G T I R) := R
variable {I₀ Q₀ : Type} {R₀ : Q₀ → Type}
class Under (B : Net G T I₀ R₀) where (σ : Type) (game : Below I₀ σ R₀) (sight : Sight B σ)
variable (B : Net G T I₀ R₀) (H : Bytes → Out) [U : Under B]
abbrev Net.σ := Under.σ B
abbrev Net.below : Below I₀ B.σ R₀ := Under.game
abbrev Net.sight : Sight B B.σ := Under.sight
abbrev Net.init : M (I₀ × B.σ) := B.below.init
abbrev Net.answer : (x : Q₀) → B.σ → M (R₀ x × B.σ) := B.below.answer
variable {B} (g : Ghost B.sight)
abbrev Lawful' : Prop := Lawful B.below H g

def whose : Known G T → Party G × Party G | .made i j .. => (i, j)
def Ghost.Is (z : B.sight.St) (c : ℕ) (j : Party G) (t : Moulin.Engine.Task G) (r : T.Sid) : Prop := g.born z c = some (j, t) ∧ g.rid z c = some r
def crew (t : Moulin.Engine.Task G) : Finset (Party G) := (t.old ∪ t.new) \ G.C
def Ghost.Pays (pay : α → B.σ → ℝ≥0∞) : Prop := ∀ y z, pay y z ≤ 1 ∧ (g.lost z → pay y z = 1)
end MoulinUnaided.Whole.Pairwise
