import NistP.Formulas.LowerBound.Multiplier

/-!
# Periodic programs on one curve: the model

A run of doublings on a fixed curve holds the point over a scale `Z`. Every doubling reduces the same values, one of each
class `i`. The value of class `i` in the first period is `φ(P) Z ^ w i` for a rational function `φ` on the curve. A doubling
takes `(P, Z)` to `(2 P, ψ(P) Z ^ D)`, and the values of the next period are the same functions of the new pair.
-/
namespace NistP.LowerBound

open Polynomial

section Run
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The values of a run: `val (i, r) * Z ^ wt (i, r)` is the value of class `i` in period `r`. -/
structure Run (σ : F →ₐ[k] F) (ι : Type*) where
  D : ℕ
  w : ι → ℕ
  ψ : F
  val : ι × ℕ → F
  two_le : 2 ≤ D
  w_pos : ∀ i, 0 < w i
  val_ne : ∀ j, val j ≠ 0
  next : ∀ i r, val (i, r + 1) = σ (val (i, r)) * ψ ^ (w i * D ^ r)

variable {σ : F →ₐ[k] F} {ι : Type*} (R : Run σ ι)

/-- The weight of a value: its degree in the first scale `Z`. -/
def Run.wt (j : ι × ℕ) : ℕ := R.w j.1 * R.D ^ j.2

/-- The linear combinations of values of weight `d`. -/
def Run.level (d : ℕ) : Submodule k F := Submodule.span k (R.val '' {j | R.wt j = d})

/-- The linear combinations of products of two values, of any periods, whose weights add up to `d`. -/
def Run.products (d : ℕ) : Submodule k F :=
  Submodule.span k {f | ∃ j l, R.wt j + R.wt l = d ∧ f = R.val j * R.val l}

/-- The linear combinations of products of any number of values whose weights add up to `d`. -/
def Run.forms (d : ℕ) : Submodule k F :=
  Submodule.span k {f | ∃ m : Multiset (ι × ℕ), (m.map R.wt).sum = d ∧ f = (m.map R.val).prod}

/-- The function `x` is a quotient of two forms of one weight in the values, so that the scale cancels. -/
def Run.Determines (x : F) : Prop := ∃ d, ∃ f ∈ R.forms d, ∃ g ∈ R.forms d, g ≠ 0 ∧ x * g = f

/-- In some period, and so in all later ones, each value is a sum of products under one reduction. -/
def Run.Computes : Prop := ∀ i, ∃ r, R.val (i, r) ∈ R.products (R.wt (i, r))

/-- The values say something of the point: some quotient in which the scale cancels is not a constant. -/
def Run.Moves : Prop := ∃ j l, Transcendental k (R.val j ^ R.wt l / R.val l ^ R.wt j)

end Run

variable {k : Type*} [Field k]

/-- The function `x` as a rational function. -/
noncomputable def ratX (a b : k) : RatFn a b := toRat a b (fnX a b)
/-- The function `y` as a rational function. -/
noncomputable def ratY (a b : k) : RatFn a b := toRat a b (fnY a b)

/-- `σ` takes a function `f(P)` to `f(2 P)`: it takes the coordinates of the generic point to those of its double. -/
def IsDoubling {a b : k} [DecidableEq (RatFn a b)] (σ : RatFn a b →ₐ[k] RatFn a b) : Prop :=
  ∃ G : GenericPt a b, IsAff G (ratX a b) (ratY a b) ∧ IsAff (2 • G) (σ (ratX a b)) (σ (ratY a b))

/-- `σ` takes `f(P)` to `f(2 P)` or to `f(-2 P)`: it takes `x` to the x-coordinate of the double. -/
def IsDoublingX {a b : k} [DecidableEq (RatFn a b)] (σ : RatFn a b →ₐ[k] RatFn a b) : Prop :=
  ∃ (G : GenericPt a b) (η : RatFn a b), IsAff G (ratX a b) (ratY a b) ∧ IsAff (2 • G) (σ (ratX a b)) η

end NistP.LowerBound
