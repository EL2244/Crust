import MoulinMajority.Model.CheckField
/-! # Folding an inner product

The batched check reduces many multiplications to one inner product over Kp, and shrinks that inner product in two
folds to a single product, in the manner of distributed zero-knowledge proofs. -/
open Moulin
noncomputable section
namespace MoulinMajority.Check
open Classical Finset

/-- The ceiling of n / c. -/
def ceilDiv (n c : ℕ) : ℕ := (n + c - 1) / c

/-- The sums that the coordinator returns in one fold. -/
abbrev Sums := Fin 6400 → Kp

/-- The claim that the inner product of x and y is z. -/
structure InnerProduct where (x y : ℕ → Kp) (z : Kp)
/-- One fold. The vectors x and y are cut into len pieces of size entries, and piece j stands at the point «at» j. The
inner product of the two interpolating polynomials has degree 2 len - 2, so it is fixed by 2 len - 1 points. Point
number first is not opened, since the claimed value z fixes it. -/
structure Fold where (len size first : ℕ) («at» : ℕ → Fp)
variable (R : Fold) (c : InnerProduct)
/-- Entry n of the polynomial through the pieces of v, at r. -/
def Fold.ext (v : ℕ → Kp) (r : Kp) (n : ℕ) : Kp := through (range R.len) R.at (fun j => v (j * R.size + n)) r
/-- The inner product H of the two interpolating polynomials, at r. -/
def Fold.H (r : Kp) : Kp := ∑ n ∈ range R.size, R.ext c.x r n * R.ext c.y r n
/-- H less the mask ρ, at opened point number m. -/
def Fold.masked (ρ : ℕ → Kp) (m : ℕ) : Kp := R.H c (algebraMap Fp Kp (R.at (if m < R.first then m else m + 1))) - ρ m
/-- A share of H at point number n, from the opened sums τ and the shared masks ρ. -/
def Fold.opened (ρ : ℕ → Kp) (τ : Sums) (n : ℕ) : Kp := let H (m : ℕ) := Engine.nth τ m + ρ m
  if n < R.first then H n else if n = R.first then c.z - ∑ m ∈ Ico R.first (R.len - 1), H m else H (n - 1)
/-- The shorter claim at the random point r. -/
def Fold.folded (ρ : ℕ → Kp) (τ : Sums) (r : Kp) : InnerProduct where
  x n := if n < R.size then R.ext c.x r n else 0
  y n := if n < R.size then R.ext c.y r n else 0
  z := through (range (2 * R.len - 1)) R.at (R.opened c ρ τ) r
/-- The claim with a random pair (x₀, y₀) in front, which hides the last product when it opens. -/
def InnerProduct.cons (x₀ y₀ : Kp) : InnerProduct := ⟨fun | 0 => x₀ | n + 1 => c.x n, fun | 0 => y₀ | n + 1 => c.y n, c.z⟩
end MoulinMajority.Check
