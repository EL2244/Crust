import Mathlib
noncomputable section
namespace MoulinMajority.Check.Post
open Classical
open scoped ENNReal
variable {Q S α : Type} {R : Q → Type}

abbrev Host (R : Q → Type) (S : Type) := (x : Q) → S → PMF (R x × S)

end MoulinMajority.Check.Post
