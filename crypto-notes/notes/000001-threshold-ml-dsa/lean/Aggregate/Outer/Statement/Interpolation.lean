import Aggregate.Outer.Statement.Decoder
/-! # Koetter's interpolation for the extractor, with large polynomials dropped

This module writes Koetter's interpolation as a function and states that it solves the interpolation system of the
extractor, which list-decodes level 0 of the outer proof (section 9 of specs/aggregate-proof-system.md). The run keeps
B + 1 polynomials and drops each one whose weighted degree reaches `M`. A polynomial Q(X, Y) has the type `K[X][X]`,
whose outer variable is Y. -/

open Polynomial Finset
open scoped Classical

namespace Aggregate.Iop.Koetter

open Aggregate.Iop.Decoder

variable {K : Type} [Field K] {N : ℕ}

/-- The rank of `Q` is the largest value of (i + D j) (B + 1) + j over the nonzero coefficients Y^j of `Q`, where i is the
X-degree of that coefficient. For j at most `B`, it orders by the weighted degree i + D j and then by j. The zero
polynomial has rank 0. -/
noncomputable def rank (D B : ℕ) (Q : K[X][X]) : ℕ :=
  Q.support.sup fun j => ((Q.coeff j).natDegree + D * j) * (B + 1) + j

/-- A polynomial is live if its `rank` is below M (B + 1). For Y-degrees at most `B`, this means that its weighted degree
is below `M`. The run keeps live polynomials and drops the others. -/
def Live (D B M : ℕ) (Q : K[X][X]) : Prop := rank D B Q < M * (B + 1)

/-- One step applies a condition `c`, with point `c.1` and form `c.2`, to the B + 1 polynomials `g`, and returns `g`
unchanged if `c.2` is zero on every live polynomial. Otherwise `s` is an index of least `rank` among the live
polynomials on which `c.2` is nonzero, and `g s` is multiplied by X - c.1. Each other such polynomial `g j` becomes
c.2(g s) g j - c.2(g j) g s, and all remaining polynomials, dropped ones included, stay unchanged. -/
noncomputable def step (D B M : ℕ) (g : Fin (B + 1) → K[X][X]) (c : K × (K[X][X] → K)) :
    Fin (B + 1) → K[X][X] :=
  let J := univ.filter fun j => Live D B M (g j) ∧ c.2 (g j) ≠ 0
  if h : J.Nonempty then
    let s := (J.exists_min_image (fun j => rank D B (g j)) h).choose
    fun j => if j = s then C (X - C c.1) * g s
      else if j ∈ J then C (C (c.2 (g s))) * g j - C (C (c.2 (g j))) * g s else g j
  else g

/-- The coefficient of X^a Y^b in Q(X + x, Y + y), computed by `shiftAt`. It is the linear form of one interpolation
condition at the point (x, y). -/
noncomputable def hasse (x y : K) (a b : ℕ) (Q : K[X][X]) : K := ((shiftAt x y Q).coeff b).coeff a

/-- The list of conditions in the order of the run. For each index of the points in turn, then each b < m, then each a < m
- b, it holds the point `xs x` and the form `hasse` at (xs x, y x) for a and b. These conditions say that Q vanishes
with multiplicity `m` at each point (xs x, y x). -/
noncomputable def conds (xs y : Fin N → K) (m : ℕ) : List (K × (K[X][X] → K)) :=
  (List.finRange N).flatMap fun x => (List.range m).flatMap fun b =>
    (List.range (m - b)).map fun a => (xs x, hasse (xs x) (y x) a b)

/-- The B + 1 polynomials after the first `n` conditions of `conds`, applied by `step`. They start as 1, Y, ..., Y^B. -/
noncomputable def after (xs y : Fin N → K) (D m B M n : ℕ) : Fin (B + 1) → K[X][X] :=
  ((conds xs y m).take n).foldl (step D B M) fun j => X ^ (j : ℕ)

/-- The output of the run on the received values `y`. After all `conditions N m` steps, it returns the first live
polynomial if one exists, and zero otherwise. -/
noncomputable def koetter (xs : Fin N → K) (D m B M : ℕ) (y : Fin N → K) : K[X][X] :=
  ((List.finRange (B + 1)).find? fun j => decide (Live D B M (after xs y D m B M (conditions N m) j))).elim 0
    (after xs y D m B M (conditions N m))

/-- This states that the run solves the interpolation system `Solves` for every field and all parameters. The hypothesis
is that the count `conditions N m` is below the count `unknowns D B M` of monomials. Under it a live polynomial
remains at the end, so dropping large polynomials loses no solution. -/
def KoetterStmt : Prop :=
  ∀ (K : Type) [Field K] (N D m B M : ℕ) (xs : Fin N → K),
    conditions N m < unknowns D B M → Solves xs D m B M (koetter xs D m B M)

end Aggregate.Iop.Koetter
