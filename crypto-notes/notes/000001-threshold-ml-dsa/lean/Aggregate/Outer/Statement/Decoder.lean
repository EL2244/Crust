import Aggregate.Decoder.Statement.Roots
import Aggregate.Outer.Statement.FirstMessage
import Aggregate.Outer.Statement.OpeningByRuns
import Aggregate.Outer.Statement.Verifier
/-! # The extractor of the outer proof: list decoding at level 0

This module defines the extractor that list-decodes level 0 of the outer proof's opening, as section 9 of specs/aggregate-proof-system.md says. It decodes each
column at degree D_0 and agreement A_0 - 1 by interpolating a polynomial
Q(X, Y), whose outer variable is Y, and taking its roots Y = p(X), and it then joins the columns' lists one by one.
The module states that the join loses no element of the list of candidate witnesses, and that a check which ends in
the opening is round-by-round knowledge sound with this extractor under the listed hypotheses. It also fixes the
multiplicities and degree bounds for each agreement at level 0 of the systems in `Levels.classes`. It gives a formula
for the field products of decoding one column, while the routine that computes the decoder's output and its cost are
stated apart. -/
open Aggregate.Iop.Fields

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Decoder

variable {K : Type} [Field K] {N : ℕ}

/-- The polynomial Q(X + x, Y + y). It substitutes X + x in each coefficient of `Q`, then Y + y for the outer variable. -/
noncomputable def shiftAt (x y : K) (Q : K[X][X]) : K[X][X] :=
  (Q.map (compRingHom (X + C x))).comp (X + C (C y))

/-- `Q` interpolates the column `y` at the points `xs`. Every monomial X^i Y^j of `Q` with a non-zero coefficient has j ≤
`B` and i + `D` j < `M`. For each row x, `Q` vanishes to order `m` at the point (`xs` x, `y` x), so that the
coefficient of X^a Y^b of the shifted polynomial is zero whenever a + b < `m`. -/
def Interpolates (xs y : Fin N → K) (D m B M : ℕ) (Q : K[X][X]) : Prop :=
  (∀ j i, (Q.coeff j).coeff i ≠ 0 → j ≤ B ∧ i + D * j < M) ∧
    ∀ x a b, a + b < m → ((shiftAt (xs x) (y x) Q).coeff b).coeff a = 0

/-- The count of monomials X^i Y^j with j ≤ `B` and i + `D` j < `M`. It is the number of unknown coefficients of `Q`. -/
def unknowns (D B M : ℕ) : ℕ := ∑ j ∈ range (B + 1), (M - D * j)
/-- The count of linear conditions for vanishing to order `m` at `N` points. It is `N` times m (m + 1) / 2. -/
def conditions (N m : ℕ) : ℕ := N * (m * (m + 1) / 2)

/-- The parameters `m`, `B` and `M` serve at agreement `a` if there are fewer conditions than unknowns and `M` ≤ `m` `a`.
The first test gives a non-zero interpolating polynomial. At distinct points, the second makes every polynomial close
at agreement `a` a root of each interpolating polynomial. -/
def Serves (N D a m B M : ℕ) : Prop := conditions N m < unknowns D B M ∧ M ≤ m * a

/-- The polynomial `p` has degree at most `D`. It agrees with the column `y` on at least `a` rows, where row x compares
`p` at `xs` x with `y` x. -/
def Close (xs y : Fin N → K) (D a : ℕ) (p : K[X]) : Prop :=
  p.natDegree ≤ D ∧ a ≤ Set.ncard {x | p.eval (xs x) = y x}

/-- The solver `sol` returns, for each column, a non-zero polynomial that interpolates that column. It is defined on every
column, and the points, `D`, `m`, `B` and `M` are fixed. -/
def Solves (xs : Fin N → K) (D m B M : ℕ) (sol : (Fin N → K) → K[X][X]) : Prop :=
  ∀ y, sol y ≠ 0 ∧ Interpolates xs y D m B M (sol y)

/-- The candidates of a non-zero column `y` are the roots Y = p(X) of `sol y` that have degree at most `D`. There are none
if `sol y` is the zero polynomial. A zero column, such as one past the committed columns, has the single candidate
zero and calls no solver. -/
noncomputable def cands (D : ℕ) (sol : (Fin N → K) → K[X][X]) (y : Fin N → K) : Finset K[X] :=
  if y = 0 then {0} else (sol y).roots.toFinset.filter fun p => p.natDegree ≤ D

/-- A search for roots over the field `K`. The field `find` maps a degree bound D and a polynomial Q(X, Y) to a list of
polynomials in X. The order of this list fixes the order of a column's candidates. -/
class Search (K : Type) [Field K] where
  find : ℕ → K[X][X] → List K[X]
/-- The search is correct for each degree bound `D` and each non-zero `Q`. Its list has no repeats. It holds exactly the
roots Y = p(X) of `Q` that have degree at most `D`. -/
def Finds (K : Type) [Field K] [Search K] : Prop :=
  ∀ D (Q : K[X][X]), Q ≠ 0 → (Search.find D Q).Nodup ∧
    (Search.find D Q).toFinset = Q.roots.toFinset.filter fun p => p.natDegree ≤ D
noncomputable instance : Search Fields.K :=
  ⟨fun D Q => (Aggregate.Roots.search 64 (List.ofFn β) D (Aggregate.Roots.rows Q)).val.map RootSearch.ofPath⟩
/-- The candidates of the column `y` as a list, in the order of the search. It is the list of the zero polynomial alone if
`y` is zero, and `Search.find D (sol y)` otherwise. If `Finds` holds and `sol y` is non-zero, it lists each element of
`cands D sol y` once. -/
noncomputable def candList [Search K] (D : ℕ) (sol : (Fin N → K) → K[X][X]) (y : Fin N → K) : List K[X] :=
  if y = 0 then [0] else Search.find D (sol y)

/-- An interpolating polynomial exists. Over any field, at any points and for any column, take parameters with fewer
conditions than unknowns. Then some non-zero `Q` interpolates the column. -/
def InterpStmt : Prop :=
  ∀ (K : Type) [Field K] (N D m B M : ℕ) (xs y : Fin N → K),
    conditions N m < unknowns D B M → ∃ Q, Q ≠ 0 ∧ Interpolates xs y D m B M Q

/-- Close polynomials are roots, and there are few roots. Assume the points `xs` are distinct and `Q` interpolates the
column. If `M` ≤ `m` `a`, each polynomial close at agreement `a` is a root of `Q`, and if `Q` is non-zero it has at
most `B` roots. Also, if `D` < `a`, the only polynomial close to the zero column is zero. -/
def RootStmt : Prop :=
  ∀ (K : Type) [Field K] (N D a m B M : ℕ) (xs y : Fin N → K), Function.Injective xs →
    (∀ Q, Interpolates xs y D m B M Q → (M ≤ m * a → ∀ p, Close xs y D a p → Q.eval p = 0) ∧
      (Q ≠ 0 → Set.encard {p | Q.eval p = 0} ≤ B)) ∧
    (D < a → ∀ p, Close xs 0 D a p → p = 0)

/-- The join of the columns' lists. Step 0 holds the empty tuple. Step t + 1 extends each tuple of step t by each
candidate in `R` t and keeps the tuples that agree with the word `w` in all their columns at once on at least `a`
rows. -/
noncomputable def join (xs : Fin N → K) (a : ℕ) (w : ℕ → Fin N → K) (R : ℕ → Finset K[X]) :
    (t : ℕ) → Finset (Fin t → K[X])
  | 0 => {fun i => i.elim0}
  | t + 1 => ((join xs a w R t ×ˢ R t).image fun c => (Fin.snoc c.1 c.2 : Fin (t + 1) → K[X])).filter
      fun P => a ≤ Set.ncard {x | ∀ j : Fin (t + 1), (P j).eval (xs x) = w j x}

/-- The list form of `join`: tuples of `t` polynomials, built column by column from the one empty tuple. Step `t + 1`
extends each kept tuple, in order, by each candidate of `R t`, in order. It keeps a longer tuple `P` if at least `a`
rows `x` have `P j` at the point `xs x` equal to `w j x` for every column `j` of the tuple. -/
noncomputable def joinList (xs : Fin N → K) (a : ℕ) (w : ℕ → Fin N → K) (R : ℕ → List K[X]) :
    (t : ℕ) → List (Fin t → K[X])
  | 0 => [fun i => i.elim0]
  | t + 1 => ((joinList xs a w R t).flatMap fun c => (R t).map fun p => (Fin.snoc c p : Fin (t + 1) → K[X])).filter
      fun P => decide (a ≤ (List.finRange N).countP fun x => decide (∀ j : Fin (t + 1), (P j).eval (xs x) = w j x))

/-- The join loses no element and stays small. Assume distinct points, `N` `D` < (`A` - 1)^2 and `A` - 1 ≤ `N`. Assume
also that for each j < `t`, `R` j holds only polynomials of degree at most `D` and holds every polynomial close to
column j at agreement `A` - 1. Then the join of `t` columns at agreement `A` - 1 equals `listOf`, the tuples of degree
at most `D` that agree with all these columns at once on at least `A` - 1 rows. It has at most `listBound` `N` `D` `A`
elements. -/
def JoinStmt : Prop :=
  ∀ (K : Type) [Field K] (N D A t : ℕ) (xs : Fin N → K) (w : ℕ → Fin N → K) (R : ℕ → Finset K[X]),
    Function.Injective xs → N * D < (A - 1) ^ 2 → A - 1 ≤ N →
    (∀ j < t, (∀ p ∈ R j, p.natDegree ≤ D) ∧ ∀ p, Close xs (w j) D (A - 1) p → p ∈ R j) →
    (join xs (A - 1) w R t : Set (Fin t → K[X])) = listOf xs D (A - 1) (fun j : Fin t => w j) ∧
      (join xs (A - 1) w R t).card ≤ listBound N D A

/-- The length M_0 = 2^depth_0 of level 0's code, where depth_0 = `mu` - k + rate. It is the number of rows of level 0's
word. -/
abbrev rowsOf (mu : ℕ) (l : Lv) : ℕ := 2 ^ (mu - l.k + l.rate)
/-- The degree bound D_0 = 2^(`mu` - k) - 1 + k of level 0. The extra k comes from the affine folds. -/
abbrev degOf (mu : ℕ) (l : Lv) : ℕ := 2 ^ (mu - l.k) - 1 + l.k

section Level
variable (cm : ℕ → K) (mu : ℕ) (l : Lv) (sol : (Fin (rowsOf mu l) → K) → K[X][X])

/-- This set holds the candidates of column `t` of level 0's word `f`, where `f` x `t` is the entry at row x. A zero
column has the single candidate zero. Any other column has the roots of degree at most D_0 of the polynomial that
`sol` returns, and none if that polynomial is zero. -/
noncomputable def column (f : ℕ → ℕ → K) (t : ℕ) : Finset K[X] :=
  cands (degOf mu l) sol fun x => f x t

/-- The list of candidates for column `t` of the word `f` committed at level 0, where `f x t` is the entry at row `x` and
column `t`. It reads the rows below `rowsOf mu l` and uses the degree bound `degOf mu l`. -/
noncomputable def columnList [Search K] (f : ℕ → ℕ → K) (t : ℕ) : List K[X] := candList (degOf mu l) sol fun x => f x t
/-- The list form of `decoded`: the join of the candidate lists of the first `t` columns of the word `f`. Row `x` has the
evaluation point `cm x`, and each step keeps the tuples that agree with `f` on at least `l.A - 1` rows in all columns
joined so far. -/
noncomputable def decodedList [Search K] (f : ℕ → ℕ → K) (t : ℕ) : List (Fin t → K[X]) :=
  joinList (fun x : Fin (rowsOf mu l) => cm x) (l.A - 1) (fun t x => f x t) (columnList mu l sol f) t

/-- The join of the first `t` columns of level 0's word `f`. It uses agreement A_0 - 1 and points `cm` x. -/
noncomputable def decoded (f : ℕ → ℕ → K) (t : ℕ) : Finset (Fin t → K[X]) :=
  join (fun x : Fin (rowsOf mu l) => cm x) (l.A - 1) (fun t x => f x t) (column mu l sol f) t

/-- The extractor. It reads level 0's word alone and decodes all 2^k columns. It returns the table of the first decoded
tuple that is a witness, in the order of the join, and the zero table if there is none. -/
noncomputable def extGS [Search K] (Wit : (ℕ → K) → Prop) (f : ℕ → ℕ → K) : ℕ → K :=
  ((decodedList cm mu l sol f (2 ^ l.k)).find? fun P => decide (Wit (tupleTable (mu - l.k) l.k P))).elim 0
    (tupleTable (mu - l.k) l.k)

end Level

/-- The extractor has no error. Assume that the search lists the roots (`Finds`), that `cm` is injective below 2^27, k ≤
`mu`, k ≤ 2^(`mu` - k) and depth_0 ≤ 27. Assume also M_0 D_0 < (A_0 - 1)^2, A_0 - 1 ≤ M_0, `M` ≤ `m` (A_0 - 1), and
that `sol` solves at level 0. Then the tables of the decoded tuples are exactly `Candidates`, `extGS` returns a
witness whenever `Candidates` contains one, and each step of the join tests at most `listBound` times max 1 `B` pairs. -/
def ExtGSStmt : Prop :=
  ∀ (K : Type) [Field K] [Search K] [Fact (Finds K)] (cm : ℕ → K) (mu m B M : ℕ) (l : Lv)
    (sol : (Fin (rowsOf mu l) → K) → K[X][X]) (Wit : (ℕ → K) → Prop) (f : ℕ → ℕ → K),
    Set.InjOn cm (Set.Iio (2 ^ 27)) → l.k ≤ mu → l.k ≤ 2 ^ (mu - l.k) → mu - l.k + l.rate ≤ 27 →
    rowsOf mu l * degOf mu l < (l.A - 1) ^ 2 → l.A - 1 ≤ rowsOf mu l → M ≤ m * (l.A - 1) →
    Solves (fun x : Fin (rowsOf mu l) => cm x) (degOf mu l) m B M sol →
    tupleTable (mu - l.k) l.k '' decoded cm mu l sol f (2 ^ l.k) = Candidates cm mu l f ∧
    ((∃ W ∈ Candidates cm mu l f, Wit W) → Wit (extGS cm mu l sol Wit f)) ∧
    ∀ t < 2 ^ l.k, (decoded cm mu l sol f t ×ˢ column mu l sol f t).card ≤
      listBound (rowsOf mu l) (degOf mu l) l.A * max 1 B

/-- The outer proof's opening is round-by-round knowledge sound, with `extGS` as its extractor. The hypotheses are that
the search lists the roots (`Finds`), that the system's levels start with `l` and meet `levelsOk` at error κ with 2 ≤
`nz`, that `cm` is injective below 2^27, that `dec` gives zero from column `cols` on, and that `acc` and `dec` realise
the opening `outerCheck` after `front`. It also assumes that every table which is zero from `cols` 2^(mu - k) on and
is no witness dooms the linear claim of `front` at error κ. Last, `sol` solves at level 0 with `M` ≤ `m` (A_0 - 1).
Then a round-by-round extractor for `n` + 1 rounds with error κ exists, and it applies `extGS` to the decoded first
message. -/
def ExtRbrStmt : Prop :=
  ∀ (K E : Type) [Field K] [Search K] [Fact (Finds K)] [Field E] [Algebra K E] [Fintype E] [CharP E 2] (nz cols m B M : ℕ)
    (κ : ℚ) (cm : ℕ → K) (kd : Kind) (l : Lv) (rest : List Lv) (St Msg Str : Type) [Fintype Str]
    [Nonempty Str] (Wit : St → (ℕ → K) → Prop) (front : St → Prot (E × (ℕ → E)))
    (dec : St → Msg → ℕ → ℕ → K) (acc : St → List (Msg × Str) → Msg → Prop) (n : ℕ)
    (sol : (Fin (rowsOf kd.mu l) → K) → K[X][X]),
    kd.levels = l :: rest → 2 ≤ nz → levelsOk (Fintype.card E) nz κ kd.mu kd.levels →
    Set.InjOn cm (Set.Iio (2 ^ 27)) → (∀ x g r t, cols ≤ t → dec x g r t = 0) →
    (∀ x (W : ℕ → K), (∀ y, cols * 2 ^ (kd.mu - l.k) ≤ y → W y = 0) → ¬ Wit x W →
      Doomed (ENNReal.ofReal κ)
        (fun o => ∑ y ∈ range (2 ^ kd.mu), o.2 y * algebraMap K E (W y) = o.1) (front x)) →
    (∀ x, RealisesFirst (acc x) n (dec x) fun f =>
      outerCheck nz (fun r => algebraMap K E (cm r)) kd (front x) fun r t => algebraMap K E (f r t)) →
    M ≤ m * (l.A - 1) → Solves (fun x : Fin (rowsOf kd.mu l) => cm x) (degOf kd.mu l) m B M sol →
    ∃ h : RBR (n + 1) Wit acc (ENNReal.ofReal κ),
      ∀ x tr g, h.E x tr g = extGS cm kd.mu l sol (Wit x) (dec x (firstMsg tr g))

/-- The choice of (`m`, `B`, `M`) in whole numbers, with s = (`m` + 1/2) sqrt(`N` / `D`). `M` is the ceiling of `D` s, `B`
is the ceiling of s less one, and `D` `B` < `M`. `m` is at least 1 and is the least multiplicity with `M` ≤ `m` `a`:
each smaller multiplicity i has i `a` below (i + 1/2) sqrt(`N` `D`). -/
def Ledger (N D a m B M : ℕ) : Prop :=
  ((2 * m + 1) ^ 2 * N * D ≤ 4 * M ^ 2 ∧ 4 * (M - 1) ^ 2 < (2 * m + 1) ^ 2 * N * D) ∧
  (4 * B ^ 2 * D < (2 * m + 1) ^ 2 * N ∧ (2 * m + 1) ^ 2 * N ≤ 4 * (B + 1) ^ 2 * D ∧ D * B < M) ∧
  1 ≤ m ∧ M ≤ m * a ∧ ∀ i < m, 4 * (i * a) ^ 2 < (2 * i + 1) ^ 2 * N * D

/-- The count of field products for decoding one column. It adds four terms: the interpolation, the search for roots, the
values of each candidate on the rows, and the tests of the join. `Aggregate.Decode.Written` proves this count for a
routine. -/
def products (N D a m B M : ℕ) : ℕ :=
  4 * (B + 1) * unknowns D B M * conditions N m + (D + 1) * B * (B + 1) ^ 2 * (M + 4097) +
    B * N * (D + 1) + listBound N D (a + 1) * B * N

/-- This list holds the decoding parameters for each agreement A_0 at level 0 of the systems in `Levels.classes`. Each
entry is (A_0, `m`, `B`, `M`, `low`), with the multiplicity `m`, the bound `B` on the degree in Y and the strict bound
`M` on the weighted degree i + D j. The number `low` is a smaller multiplicity at which, as `ExtPinsStmt` claims, no
choice of the two degree bounds meets `Serves` at agreement A_0 - 1. -/
def choices : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (772707, 12, 565, 9269605, 11), (265977, 35, 567, 9307532, 32), (1538342, 14, 328, 21503022, 12),
  (1076211, 20, 327, 21496628, 17), (774219, 12, 565, 9269605, 10), (379079, 23, 531, 8713428, 21)]

/-- For each pair in `pins.zip Levels.classes`, the system has a level 0, written `l`, with `N` rows and degree bound `D`,
and `choices` lists values `m`, `B`, `M` and `low` for its agreement `l.A`. At agreement `l.A - 1` the values `m`, `B`
and `M` meet `Ledger` and `Serves`, and a solver exists at the points `Fields.cm x`. As a control, 1 <= `low` < `m`,
and no `B'` and `M'` serve at multiplicity `low`. The system commits at most 64 columns, and 64 times the count
`products` times 2^15 gates a product is under 2^94.81. This last bound evaluates a formula and ties it to no program. -/
def ExtPinsStmt : Prop :=
  ∀ pc ∈ pins.zip Levels.classes, ∃ l rest m B M low, pc.2.2.levels = l :: rest ∧
    (l.A, m, B, M, low) ∈ choices ∧
    let N := rowsOf pc.2.2.mu l
    let D := degOf pc.2.2.mu l
    Ledger N D (l.A - 1) m B M ∧ Serves N D (l.A - 1) m B M ∧
    (∃ sol, Solves (fun x : Fin N => Fields.cm x) D m B M sol) ∧
    (1 ≤ low ∧ low < m ∧ ∀ B' M', ¬ Serves N D (l.A - 1) low B' M') ∧
    pc.1.cols ≤ 64 ∧ (64 * products N D (l.A - 1) m B M * 2 ^ 15) ^ 100 < 2 ^ 9481

end Aggregate.Iop.Decoder
