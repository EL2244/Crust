import Sylvanite.Proof.Math.Sponge.Hat
import Sylvanite.Proof.Math.Sponge.Bad
/-! The sponge is indifferentiable from a random oracle. -/
namespace Sylvanite.Sponge
variable {M R C : Type} (S : Sponge M R C) [DecidableEq M] [Fintype R] [Fintype C] [Nonempty R]
  [Nonempty C] [DecidableEq R] [DecidableEq C]

/-- **Indifferentiability**, with advantage `N² / |C|` for `N` calls of the permutation. -/
theorem indiff (l : ℕ) : S.Indiff l fun N => (N : ENNReal) ^ 2 / Fintype.card C :=
  S.indiff_of_bad S.badGoal

end Sylvanite.Sponge
