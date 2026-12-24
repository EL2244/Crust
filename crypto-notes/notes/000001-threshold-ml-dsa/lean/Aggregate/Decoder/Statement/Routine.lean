import Aggregate.Decoder.Statement.Coordinates
import Aggregate.Decoder.Statement.Interpolation
open Aggregate.Iop.Decoder Aggregate.Iop.Fields

/-!
# The list decoder as a routine, with its field products counted

The extractors of the hash-based proofs call the list decoder with Koetter's interpolation. This file writes it as one
routine. For each column of the word it runs Koetter's interpolation and the search for roots, and evaluates each candidate
at all rows. It joins the columns' lists and lists their tables. The decoder returns the first table that passes a test.

The routine asks for each product by `mul`, and its cost is the count of these steps. The rest is read from its text and is
not proved. Sums, comparisons and moves stay under the counted terms if tables are arrays with access at unit cost, which
hold 2^37 to 2^52 bits. The price of 2^15 gates a product is a convention: a schoolbook product takes about 2^13, and the
rest allows for these steps. The tests are counted and not priced. By hand, all tests of an outer relation take about 2^72
gates for dense matrices of 2^21 rows and 2^22 columns, and those on 2^14 slots about 2^62 with schoolbook ring products. An extractor also
replays the check and reads the word's 2^19 to 2^26 rows from its record of calls, which is not counted here: an index of the record
and about 2^31 lookups, by an estimate. The middle
proofs of trees have no decoder.
-/

namespace Aggregate.Decode
open Aggregate.Iop Aggregate.Counted

section Routine
variable {K : Type} [Zero K] [One K] [Add K] [Sub K] [DecidableEq K] {N : ℕ}

/-- The value at `x`, by Horner's rule: one product for each coefficient. -/
def horner (x : K) : List K → Run K K
  | [] => pure 0
  | a :: p => do
    let t ← horner x p
    let u ← mul x t
    pure (a + u)
/-- The candidates of the column `y`, each with its first `2^n` coordinates and with the rows on which it agrees with
`y`. A zero column has the candidate zero alone, at no cost. -/
def candidates (bs : List K) (xs : Fin N → K) (D n : ℕ) (c : ℕ × ℕ × ℕ) (y : Fin N → K) :
    Run K (List (List K × List Bool)) :=
  if ∀ r, y r = 0 then pure [([], List.replicate N true)] else do
    let Q ← Interp.solve xs y D c.1 c.2.1 c.2.2
    let ps ← Roots.search bs.length bs D Q
    each (fun p => do
      let v ← each (fun r => do
        let t ← horner (xs r) p
        pure (decide (t = y r))) (List.finRange N)
      pure (coords n p, v)) ps
/-- The join. It extends each kept tuple by each candidate of the next column, and keeps the tuples that agree with the
word on at least `a` rows. A pair takes `N` operations on bits. -/
def joined (N a : ℕ) (R : List (List (List K × List Bool))) : ℕ → List (List (List K) × List Bool)
  | 0 => [([], List.replicate N true)]
  | t + 1 => ((joined N a R t).flatMap fun u => (R.getD t []).map fun p =>
      (u.1 ++ [p.1], List.zipWith (· && ·) u.2 p.2)).filter fun u => a ≤ u.2.count true
/-- The table of a tuple, column after column, with `2^n` entries for each. -/
def tableOf (n : ℕ) (T : List (List K)) (i : ℕ) : K := (T.getD (i / 2 ^ n) []).getD (i % 2 ^ n) 0
/-- The candidates of all columns of the word `f`, at the points `cm` and with a basis `bs` of `K` over two elements. -/
def columnsOf (bs : List K) (cm : ℕ → K) (mu : ℕ) (l : Lv) (c : ℕ × ℕ × ℕ) (f : ℕ → ℕ → K) :=
  each (fun t => candidates bs (fun r : Fin (rowsOf mu l) => cm r) (degOf mu l) (mu - l.k + 1) c fun r => f r t)
    (List.range (2 ^ l.k))
/-- The tables of the joined tuples, in order. -/
def routine (bs : List K) (cm : ℕ → K) (mu : ℕ) (l : Lv) (c : ℕ × ℕ × ℕ) (f : ℕ → ℕ → K) : Run K (List (ℕ → K)) := do
  let R ← columnsOf bs cm mu l c f
  pure ((joined (rowsOf mu l) (l.A - 1) R (2 ^ l.k)).map fun u => tableOf (mu - l.k) u.1)
end Routine

/-- Koetter's interpolation for a level, at the multiplicity, degree in `Y` and weighted degree `c`. -/
noncomputable abbrev interp (mu : ℕ) (l : Lv) (c : ℕ × ℕ × ℕ) :=
  Koetter.koetter (fun r : Fin (rowsOf mu l) => Fields.cm r) (degOf mu l) c.1 c.2.1 c.2.2
/-- The level lies within the radius and depth that the analysis asks for, and has lists of fewer than 4,096 tables. The
counts `c` serve, and the `products` of all `2^k` columns together stay under `2^gates` gates at 2^15 gates a product. -/
def Priced (mu : ℕ) (l : Lv) (c : ℕ × ℕ × ℕ) (gates : ℕ) : Prop :=
  let N := rowsOf mu l; let D := degOf mu l
  (l.k ≤ mu ∧ l.k ≤ 2 ^ (mu - l.k) ∧ mu - l.k + l.rate ≤ 27 ∧ N * D < (l.A - 1) ^ 2 ∧ l.A - 1 ≤ N ∧
      listBound N D l.A < 4096) ∧
    c.2.2 ≤ c.1 * (l.A - 1) ∧ conditions N c.1 < unknowns D c.2.1 c.2.2 ∧
    2 ^ l.k * products N D (l.A - 1) c.1 c.2.1 c.2.2 * 2 ^ 15 < 2 ^ gates
open Classical in
/-- The list decoder, which runs only within the price `2^gates` and else gives zero. So each call shows its price. -/
noncomputable def listDecode (mu : ℕ) (l : Lv) (c : ℕ × ℕ × ℕ) (gates : ℕ) (ok : (ℕ → Fields.K) → Prop)
    (f : ℕ → ℕ → Fields.K) : ℕ → Fields.K :=
  if Priced mu l c gates then extGS Fields.cm mu l (interp mu l c) ok f else 0

open Classical in
/-- **The routine is the decoder, within the count.** The decoder returns the first listed table that meets `ok`. The list has
at most `L` tables, for the bound `L` on lists, each zero from `2^mu` on. The products stay under `products` for each column,
so under `2^gates` gates. They leave its last term free for the join, where each step treats at most `L · max 1 B` pairs. -/
def Written : Prop :=
  ∀ (mu : ℕ) (l : Lv) (c : ℕ × ℕ × ℕ) (gates : ℕ) (f : ℕ → ℕ → Fields.K), Priced mu l c gates →
    let N := rowsOf mu l; let D := degOf mu l; let L := listBound N D l.A
    let bs := List.ofFn β; let run := routine bs Fields.cm mu l c f
    let R := (columnsOf bs Fields.cm mu l c f).val
    (∀ ok, listDecode mu l c gates ok f = (run.val.find? fun W => decide (ok W)).getD 0) ∧
    run.val.length ≤ L ∧ (∀ W ∈ run.val, ∀ i, 2 ^ mu ≤ i → W i = 0) ∧
    run.cost + 2 ^ l.k * (L * c.2.1 * N) ≤ 2 ^ l.k * products N D (l.A - 1) c.1 c.2.1 c.2.2 ∧
    run.cost * 2 ^ 15 < 2 ^ gates ∧
    ∀ t ≤ 2 ^ l.k, (joined N (l.A - 1) R t).length ≤ L ∧ (R.getD t []).length ≤ max 1 c.2.1

end Aggregate.Decode
