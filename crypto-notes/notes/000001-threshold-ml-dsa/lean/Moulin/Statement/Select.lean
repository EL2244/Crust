import Moulin.Statement.Verdict
/-! # The two sets of the three-round form

The three-round form tests the mask `r` with two polynomials of degree seven at most. One vanishes on a set of cells, and
the other on a set of octets, where octet `h` holds the cells `8 h` to `8 h + 7`. The admitted cells form one run on the ring
of 120 cells, and a walk down from its top picks both sets. The locks that carry the two tests, false replies and the
streams under the seeds are not modelled here. -/
noncomputable section
namespace Moulin.Select
open Classical
variable (ρ : Row) (v : Fp)

/-- The cell `d` places below `j` on the ring. -/
def down (j d : ℕ) : ℕ := (j + 120 - d) % 120
/-- Step 1: the admitted cell whose successor is not admitted. -/
def top : ℕ := ((List.range 120).find? fun a => decide (Admitted ρ v a ∧ ¬ Admitted ρ v ((a + 1) % 120))).getD 0
/-- Steps 2 and 4: while `go` holds and the cell is admitted, take it and go down by one, `n` times at most. -/
def cells (go : ℕ → List ℕ → Prop) : ℕ → ℕ × List ℕ → ℕ × List ℕ
  | 0, s => s
  | n + 1, s => if go s.1 s.2 ∧ Admitted ρ v s.1 then cells go n (down s.1 1, s.1 :: s.2) else s
/-- Step 3: while eight cells are admitted, take their octet and go down by eight, `n` times at most. -/
def octets : ℕ → ℕ × List ℕ → ℕ × List ℕ
  | 0, s => s
  | n + 1, s => if ∀ i < 8, Admitted ρ v (down s.1 i) then octets n (down s.1 8, s.1 / 8 :: s.2) else s
/-- The set of cells and the set of octets. The bound of seven steps is the specification's cap on octets in step 3, and the tests of steps 2 and 4 fail after seven steps at most. -/
def select : List ℕ × List ℕ :=
  let a := cells ρ v (fun j _ => j % 8 ≠ 7) 7 (top ρ v, [])
  let b := octets ρ v 7 (a.1, [])
  ((cells ρ v (fun _ J => J.length < 7) 7 (b.1, a.2)).2, b.2)
/-- Outcome 1 on a chosen cell, and outcome 2 on a cell of a chosen octet. -/
def Opens (d : Fin 2) (j : ℕ) : Prop := if d = 0 then j ∈ (select ρ v).1 else j / 8 ∈ (select ρ v).2
/-- At both rows the two sets split the admitted cells, so `Verdict.FairSplit` covers the test. Each set has seven members
at most, and together they hold the 55 cells from the top of the run down, where `E` has most of its mass. -/
def Claim : Prop := ∀ ρ ∈ [Row.small, Row.large], (∃ D : Verdict.Split ρ 2, D.opens = Opens ρ) ∧ ∀ v,
  (select ρ v).1.length ≤ 7 ∧ (select ρ v).2.length ≤ 7 ∧ ∀ i < 55, ∃ d, Opens ρ v d (down (top ρ v) i)
end Moulin.Select
