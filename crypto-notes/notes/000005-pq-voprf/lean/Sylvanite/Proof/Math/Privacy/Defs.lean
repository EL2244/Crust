import Sylvanite.Spec.Math.Privacy.Defs
import Mathlib
import Sylvanite.Spec.Oracle
/-!
# Discrete Gaussians and Bin_1 matrices

Widths follow the lattice convention: width s means weight exp(-π x² / s²).
Distances between laws are `Sylvanite.Close` (statistical distance).
-/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators

/-- Discrete Gaussian on ℤ with width s and centre c. -/
noncomputable def dGauss (s c : ℝ) : PMF ℤ :=
  weighted fun x => rho ((x - c) ^ 2 / s ^ 2)

/-- Centred discrete Gaussian on a group with integer coordinates `coord`. -/
noncomputable def gaussOn {G ι : Type*} [AddCommGroup G] [Fintype ι]
    (coord : G ≃+ (ι → ℤ)) (s : ι → ℝ) : PMF G :=
  (dGaussVec s 0).map coord.symm

open Classical in
/-- Discrete Gaussian on the coset {β | π β = μ}. The length measured is that of
a = T' β / p (in the protocol T' is multiplication by t' = p / t, so β = t a), about centre δ. -/
noncomputable def cosetGauss {B Φ D : Type*} [AddCommGroup B] [AddCommGroup Φ] [Fintype D]
    (T' : B →+ (D → ℤ)) (p : ℕ) (π : B →+ Φ) (s : ℝ) (δ : D → ℝ) (μ : Φ) : PMF B :=
  weighted fun β => if π β = μ then rho (∑ i, ((T' β i : ℝ) / p - δ i) ^ 2 / s ^ 2) else 0

/-- The squared Euclidean length of an integer vector. -/
def sqNorm {ι : Type*} [Fintype ι] (x : ι → ℤ) : ℝ := ∑ i, (x i : ℝ) ^ 2

/-- The matrix with entries e (ρ j i) for uniform ρ. It has independent Bin_1 entries when
`Projection.IsBin1 e` holds. -/
noncomputable def binMat {Ω : Type*} [Fintype Ω] [Nonempty Ω] (e : Ω → ℤ) (J I : Type*)
    [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I] : PMF (Matrix J I ℤ) :=
  (PMF.uniformOfFintype (J → I → Ω)).map fun r => Matrix.of fun j i => e (r j i)

end Sylvanite.Privacy
