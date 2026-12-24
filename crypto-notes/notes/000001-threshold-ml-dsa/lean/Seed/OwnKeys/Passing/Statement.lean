import Seed.OwnKeys.Statement.Scheme
/-! # One verdict, with the key in the collision

Readers ignore releases that fail the check, so a split needs more than a collision of digests: two releases of one
party that give both its digest and its key. -/
noncomputable section
namespace Seed.OwnKeys.Passing
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W) (H : Hashes N V W L Lb Sd C) (tb : Table N W EK) (l : Lb)
/-- Two releases of one party pass the check on one table. -/
def TwoPass (g g' : Fin N → Option W) : Prop :=
  ∃ j, ∃ r ∈ g j, ∃ r' ∈ g' j, r ≠ r' ∧ Passes k H tb j r ∧ Passes k H tb j r'
/-- Two plain readers that decide agree, unless a reader misses the sender's key with a key of the same tag, or two
releases of one party pass. -/
def OneVerdictPassing : Prop := Fit x tb → ∀ b g g', read x k H tb l b g false ≠ .wait → read x k H tb l b g' false ≠ .wait →
  read x k H tb l b g false = read x k H tb l b g' false ∨
    TagMet x k H tb l b g ∨ TagMet x k H tb l b g' ∨ TwoPass k H tb g g'
end Seed.OwnKeys.Passing
