import Common.Laws
import MoulinMajority.Model.Fold
/-! # The gap of an inner product, and the form of a fold -/
open Moulin
noncomputable section
namespace MoulinMajority.Check
open Classical Finset
variable {ι M N : Type}

def Affine [AddCommGroup M] [Module Fp M] [AddCommGroup N] [Module Fp N] (f : M → N) : Prop :=
  ∃ (L : M →ₗ[Fp] N) (c : N), ∀ a, f a = L a + c

/-- The claimed value less the products of the entries from `a` to `b - 1`. A claim is true if its whole gap is 0. -/
def InnerProduct.gap (c : InnerProduct) (a b : ℕ) : Kp := c.z - ∑ i ∈ Ico a b, c.x i * c.y i
/-- The gap that the round reads: the pieces from the number `first` on. -/
def Fold.gap (R : Fold) (c : InnerProduct) : Kp := c.gap (R.first * R.size) (R.len * R.size)
/-- The point that is left out holds a piece, the points differ, and a field holds the opened values. -/
def Fold.Ok (R : Fold) : Prop := R.first < R.len ∧ Set.InjOn R.at (range (2 * R.len - 1)) ∧ 2 * R.len - 2 ≤ 6400

end MoulinMajority.Check
