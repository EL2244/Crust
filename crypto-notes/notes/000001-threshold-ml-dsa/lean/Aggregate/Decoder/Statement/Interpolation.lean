import Aggregate.Outer.Statement.Interpolation

/-!
# What Koetter's interpolation costs

This file writes Koetter's interpolation as a routine on tables of coefficients and counts its field products. It states
that the routine computes the polynomials of `after` and `koetter`, and that the count is at most
4 (B + 1) products for each monomial and each condition, the first term of `products`.

The routine has the type `Run K`. Its definitions see only the zero, the one, the sum, the difference and the test for
equality of `K`, and they ask for each product of two values of `K` by the step `mul`, which is counted. This covers the
binomial coefficients and the powers of a point, which the routine builds by products and sums. The count leaves out
sums and differences (at most one for each product), tests for zero (at most 2 (B + 1) for each condition), work on
ranks and indices, and access to the tables.
-/

open Finset Polynomial

namespace Aggregate.Interp
open Aggregate.Iop.Decoder Aggregate.Iop.Koetter Aggregate.Counted

/-! ## The routine -/

/-- A table with the values of `f 0`, ..., `f (n - 1)`, each computed once, and zero at all other places. It stands for an
array. -/
def tab {K β : Type} [Zero β] (f : ℕ → Run K β) : ℕ → Run K (ℕ → β)
  | 0 => pure 0
  | n + 1 => do
    let t ← tab f n
    let b ← f n
    pure (Function.update t n b)

/-- The number of powers Y^j, with j at most B, that a live polynomial can hold. -/
def top (D B M : ℕ) : ℕ := ((range (B + 1)).filter fun j => D * j < M).card

/-- The pairs (a, b) with a + b < m, in the order of `conds`. -/
def pairs (m : ℕ) : List (ℕ × ℕ) := (List.range m).flatMap fun b => (List.range (m - b)).map fun a => (a, b)

/-- The state holds, for each j up to B, the rank of polynomial j as a whole number and its coefficients as a table. The
entry `tbl j b a` is the coefficient of X^a Y^b. -/
structure St (K : Type) where
  rank : ℕ → ℕ
  tbl : ℕ → ℕ → ℕ → K

section Routine
variable {K : Type} [Zero K] [One K] [Add K] [Sub K] [DecidableEq K] {N : ℕ}

/-- The sum of f i * g i over i < n, by n products. -/
def dot (f g : ℕ → K) : ℕ → Run K K
  | 0 => pure 0
  | n + 1 => do
    let s ← dot f g n
    let p ← mul (f n) (g n)
    pure (s + p)

/-- The weights of a point x. The entry (i, a) is the coefficient of X^a in (X + x)^i, which is the binomial coefficient
of i over a times x^(i - a), for i up to n and a < m. Each entry takes one product by x, so the table takes n m. -/
def weights (x : K) (m : ℕ) : ℕ → Run K (ℕ → ℕ → K)
  | 0 => pure fun _ a => if a = 0 then 1 else 0
  | i + 1 => do
    let W ← weights x m i
    let w ← tab (fun a => do
      let p ← mul x (W i a)
      pure (if a = 0 then p else p + W i (a - 1))) m
    pure (Function.update W (i + 1) w)

/-- A table with one entry `f b a` for each monomial X^a Y^b that has b ≤ B and a + D b < M. There are
`unknowns D B M` such monomials. -/
def grid (D B M : ℕ) (f : ℕ → ℕ → Run K K) : Run K (ℕ → ℕ → K) :=
  tab (fun b => tab (f b) (M - D * b)) (B + 1)

/-- The linear form `hasse` at a table `T`, from the weights `U` of x and `V` of y, by a double sum.
The inner sums take one product for each monomial, and the outer sum takes one for each power of Y. -/
def form (D B M : ℕ) (U V : ℕ → ℕ → K) (a b : ℕ) (T : ℕ → ℕ → K) : Run K K := do
  let r ← tab (fun j => dot (fun i => U i a) (T j) (M - D * j)) (top D B M)
  dot (fun j => V j b) r (top D B M)

/-- The product of a table by X - x, with one product for each monomial. Terms that leave the table are lost, which
happens only when the product is no longer live. -/
def timesLinear (D B M : ℕ) (x : K) (S : ℕ → ℕ → K) : Run K (ℕ → ℕ → K) :=
  grid D B M fun b a => do
    let p ← mul x (S b a)
    pure ((if a = 0 then 0 else S b (a - 1)) - p)

/-- The table c T - d S, with two products for each monomial. -/
def mend (D B M : ℕ) (c d : K) (T S : ℕ → ℕ → K) : Run K (ℕ → ℕ → K) :=
  grid D B M fun b a => do
    let p ← mul c (T b a)
    let q ← mul d (S b a)
    pure (p - q)

/-- One step, for the condition `c = (a, b)` at a point x. The table `v` holds the form at each live polynomial, computed
once, and zero at each dropped one. Among the polynomials with a nonzero value, `s` has the least rank. It is multiplied
by X - x, its rank grows by B + 1, and the others are mended by a multiple of it. -/
def step (D B M : ℕ) (x : K) (U V : ℕ → ℕ → K) (st : St K) (c : ℕ × ℕ) : Run K (St K) := do
  let v ← tab (fun j => if st.rank j < M * (B + 1) then form D B M U V c.1 c.2 (st.tbl j) else pure 0) (B + 1)
  match ((List.range (B + 1)).filter fun j => v j ≠ 0).argmin st.rank with
  | none => pure st
  | some s => do
    let g ← tab (fun j =>
      if j = s then timesLinear D B M x (st.tbl s)
      else if v j ≠ 0 then mend D B M (v s) (v j) (st.tbl j) (st.tbl s)
      else pure (st.tbl j)) (B + 1)
    pure ⟨Function.update st.rank s (st.rank s + (B + 1)), g⟩

/-- All conditions at one point (x, y). The weights of x and of y are tabled once for the point. -/
def row (D m B M : ℕ) (x y : K) (st : St K) : Run K (St K) := do
  let U ← weights x m (M - 1)
  let V ← weights y m (top D B M - 1)
  (pairs m).foldlM (step D B M x U V) st

/-- The whole run, from the polynomials 1, Y, ..., Y^B and their ranks. -/
def run (xs y : Fin N → K) (D m B M : ℕ) : Run K (St K) :=
  (List.finRange N).foldlM (fun st x => row D m B M (xs x) (y x) st)
    ⟨fun j => D * j * (B + 1) + j, fun j b a => if b = j ∧ a = 0 then 1 else 0⟩

/-- The run and its output, the first live polynomial. Its coefficients are listed by rows, row b for Y^b and low powers
of X first. The empty list stands for zero. -/
def solve (xs y : Fin N → K) (D m B M : ℕ) : Run K (List (List K)) := do
  let st ← run xs y D m B M
  pure (((List.finRange (B + 1)).find? fun j : Fin (B + 1) => st.rank j < M * (B + 1)).elim [] fun j =>
    (List.range (B + 1)).map fun b => (List.range (M - D * b)).map (st.tbl j b))

end Routine

/-! ## The claims -/

variable {K : Type} [Field K] {N : ℕ}

/-- The field products of the routine on the column `y`. -/
def koetterCost [DecidableEq K] (xs : Fin N → K) (D m B M : ℕ) (y : Fin N → K) : ℕ := (solve xs y D m B M).cost

/-- The table `T` holds the coefficients of `Q`. -/
def Reads (T : ℕ → ℕ → K) (Q : K[X][X]) : Prop := ∀ b a, T b a = (Q.coeff b).coeff a

/-- The rows `L` list the coefficients of `Q`, in at most B + 1 rows, with at most M - D b entries in row b. -/
def Lists (D B M : ℕ) (L : List (List K)) (Q : K[X][X]) : Prop :=
  ∑ b ∈ range L.length, monomial b (Iop.RootSearch.ofPath (L.getD b [])) = Q ∧
    L.length ≤ B + 1 ∧ ∀ b, (L.getD b []).length ≤ M - D * b

/-- **The routine computes Koetter's polynomials.** It lists the output of `koetter`. At the end of the run it also holds
the rank of each of the B + 1 polynomials and the coefficients of each live one. -/
def RunStmt : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (N D m B M : ℕ) (xs y : Fin N → K),
    Lists D B M (solve xs y D m B M).val (koetter xs D m B M y) ∧
    ∀ j : Fin (B + 1), let g := after xs y D m B M (conditions N m) j
      (run xs y D m B M).val.rank j = rank D B g ∧ (Live D B M g → Reads ((run xs y D m B M).val.tbl j) g)

/-- **The count.** With the weights included, the routine takes at most 3 S + t products for each condition and each of
the B + 1 polynomials, where S counts the monomials and t ≤ S the powers of Y. This is at most the first term of
`products`. -/
def CostStmt : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (N D m B M : ℕ) (xs y : Fin N → K),
    koetterCost xs D m B M y ≤ conditions N m * ((B + 1) * (3 * unknowns D B M + top D B M)) ∧
    koetterCost xs D m B M y ≤ 4 * (B + 1) * unknowns D B M * conditions N m

/-- **Control.** The factor 4 cannot be lowered to 3 for all sizes. At the one point (1, 1) over the rationals, with
D = m = B = 1 and M = 2, there are one condition and three monomials. The routine takes 21 products, above
3 * 2 * 3 * 1 = 18. It returns X - 1, and its second table holds Y - 1. -/
def ControlStmt : Prop :=
  let one : Fin 1 → ℚ := fun _ => 1
  conditions 1 1 < unknowns 1 1 2 ∧ koetterCost one 1 1 1 2 one = 21 ∧
  ¬ koetterCost one 1 1 1 2 one ≤ 3 * (1 + 1) * unknowns 1 1 2 * conditions 1 1 ∧
  (solve one one 1 1 1 2).val = [[-1, 1], [0]] ∧
  let T := (run one one 1 1 1 2).val.tbl 1
  (T 0 0, T 0 1, T 1 0) = (-1, 0, 1)

end Aggregate.Interp
