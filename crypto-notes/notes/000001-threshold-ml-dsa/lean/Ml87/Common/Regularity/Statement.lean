import Ml87.Common.MLDSA
-- A copy of `Common.Regularity.Statement` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # How far A y is from uniform on products of sets -/
noncomputable section
namespace Common.Regularity
open Classical Finset
open scoped BigOperators

/-- The character sum of the set `S` at the frequency `x`: the sum of `exp(2 π i x s / q)` over `s` in `S`. -/
def hat (S : Finset Fq) (x : Fq) : ℂ := ∑ s ∈ S, ZMod.stdAddChar (x * s)
/-- The adjoint of `A` for the dot product of coefficients. -/
def adj (A : Mat) (v : Vec 8 Fq) : Vec 7 Fq := fun i => ∑ k, v k * A.app (Pi.single i (1 : Fq)) k

/-! ## One matrix -/
def bound (psiY psiW : Fq → ℝ) (A : Mat) : ℝ := ∑ v ∈ univ.erase 0, (∏ k, psiW (v k)) * ∏ i, psiY (adj A v i)
/-! ## The sets of one attempt -/
/-- The `n` consecutive values from `a`. -/
def span (a : ℤ) (n : ℕ) : Finset Fq := (range n).image fun j : ℕ => ((a + j : ℤ) : Fq)
end Common.Regularity
