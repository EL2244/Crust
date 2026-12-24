import Mathlib
/-!
Definitions for the projection lemma: Bin_1 maps, the centred norm, the projection `R s + y`, uniform probability, the
periodised Gaussian `theta`, upper bounds on it and on its mean, and the bound `phi`.
-/
namespace Sylvanite.Math.Projection

open Real Finset

/-- `e` maps a uniform element of `Ω` to 0 with probability 1/2 and to 1, -1 with
probability 1/4 each. -/
structure IsBin1 {Ω : Type*} [Fintype Ω] (e : Ω → ℤ) : Prop where
  nonempty : Nonempty Ω
  zero : 2 * #{ω | e ω = 0} = Fintype.card Ω
  pos : 4 * #{ω | e ω = 1} = Fintype.card Ω
  neg : 4 * #{ω | e ω = -1} = Fintype.card Ω

/-- Squared l2 norm of the centred lift of a vector over `ZMod q`. -/
def normSq {ι : Type*} [Fintype ι] {q : ℕ} (v : ι → ZMod q) : ℤ := ∑ j, (v j).valMinAbs ^ 2

/-- `R s + y` over `ZMod q`, where `R i j = e (ρ i j)`. -/
def project {κ ι Ω : Type*} [Fintype ι] {q : ℕ} (e : Ω → ℤ) (ρ : κ → ι → Ω)
    (s : ι → ZMod q) (y : κ → ZMod q) : κ → ZMod q :=
  fun i => ∑ j, (e (ρ i j) : ZMod q) * s j + y i

open Classical in
/-- Probability of `p` under the uniform distribution on a finite type. -/
noncomputable def prob {α : Type*} [Fintype α] (p : α → Prop) : ℝ :=
  (#{a | p a} : ℝ) / Fintype.card α

/-- Periodised Gaussian with period `c`. -/
noncomputable def theta (t c v : ℝ) : ℝ := ∑' j : ℤ, exp (-t * (v + j * c) ^ 2)

/-- Upper bound on `theta t c' v` for `c' ≥ c`, `a ≤ |v|` and `0 ≤ d ≤ c' - |v|`. -/
noncomputable def thUp (t c a d : ℝ) : ℝ :=
  exp (-t * a ^ 2) + (exp (-t * d ^ 2) + exp (-t * c ^ 2)) / (1 - exp (-t * c ^ 2))

/-- Upper bound on `theta t c' (u * k)` for `c' ≥ c` and `ua ≤ u ≤ ub`. -/
noncomputable def thCell (t c ua ub : ℝ) (k : ℕ) : ℝ :=
  if ub * k ≤ c then thUp t c (ua * k) (c - ub * k) else thUp t c 0 c

/-- Upper bound on the mean of `theta t c' (u X)`, `X` a sum of `n` independent Bin_1 entries. -/
noncomputable def aCell (t c ua ub : ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range (2 * n + 1), ((2 * n).choose i : ℝ) * thCell t c ua ub ((i : ℤ) - n).natAbs) / 4 ^ n

/-- Upper bound on `∑ c_m exp (-γ (π m / c')²)` for `c' ≥ c`. -/
noncomputable def phi (t c γ : ℝ) : ℝ :=
  (1 + 2 * exp (-t * c ^ 2 / (1 + γ * t)) / (1 - exp (-t * c ^ 2 / (1 + γ * t)))) / √(1 + γ * t)

end Sylvanite.Math.Projection
