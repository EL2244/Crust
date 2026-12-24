import Pingo.Folding.Statement.Fold
import Pingo.Relation.Statement.Equations

/-! # Pingo: the relation as a system of the folding

The 37 equations of the relation, with their vectors of 512 places, are a `System`. So for maps that pick this system, a false
proof in the claims on the folding is a proof whose values miss one of (R1) to (R10) in the field. Such maps are not defined
here. The claim `claimOf` is the one that the protocol folds, by unfolding both definitions. -/
noncomputable section
namespace Pingo.Folding
open Function Relation

/-- The claim of the relation on the values `s`, with `x_*` at its place, under the weights `w` in the order of the equations. -/
def claimOf {R : Type} [CommRing R] (r : Coin.Row) (P : Public) (s : Shared R) (x : R) (w : Fin 37 → R) : Triple R :=
  let γ (ρ : Rule) := w (.ofNat _ ρ.index)
  ⟨fun i => if h : i < 512 then X P s x ⟨i, h⟩ else 0, fun i => if h : i < 512 then Y P s γ ⟨i, h⟩ else 0, Z r P s γ⟩

/-- **The relation gives a system.** For all values, masks and `x_*` there is a system with the claim of the relation, and it
holds exactly if the 37 equations hold. The value `x_*` enters `X` at place 436 alone and does not enter `Y`, as the claims on
hiding ask. -/
def FromRelation : Prop :=
  ∀ {F : Type} [Field F] (r : Coin.Row) (P : Public) (s : Shared F),
    (∀ x μ, ∃ E : System F 37 9, E.claim = claimOf r P s x ∧ E.mask = μ ∧ (E.Holds ↔ Relation.Holds r P s)) ∧
    ∀ x w, (claimOf r P s x w).X = update (claimOf r P s 0 w).X 436 x ∧ (claimOf r P s x w).Y = (claimOf r P s 0 w).Y

end Pingo.Folding
