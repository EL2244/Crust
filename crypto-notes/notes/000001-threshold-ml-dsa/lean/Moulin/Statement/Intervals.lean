import Moulin.Statement.Verdict
/-! # Nine aligned intervals of cells

This is a variant of the three-round form. The specified form picks two sets (Moulin.Statement.Select). The variant
covers the admitted cells by at most nine aligned intervals, whose sizes are fixed, and prepares one test of equality for
each size. Locks, false replies and the streams under the seeds are not modelled. The admitted cells form one run on a
ring of 128 places, of which 120 to 127 hold no value, and the walk wraps from place 0 to place 127. Going down from the top of the run, each interval is
taken if it is aligned at the current edge and lies inside the run. -/
noncomputable section
namespace Moulin.Intervals
open Classical
variable (ρ : Row)

/-- A place may be covered if it is an admitted cell or holds no value. -/
def Free (v : Fp) (j : ℕ) : Prop := j < 120 → Admitted ρ v j
/-- The top cell of the run. -/
def topCell (v : Fp) : Option ℕ := (List.range 120).find? fun a => decide (Free ρ v a ∧ ¬ Free ρ v ((a + 1) % 120))
/-- The edge at which the intervals start. -/
def top (v : Fp) : ℕ := match topCell ρ v with
  | some a => if a < 119 then a + 1 else 128
  | none => 128
/-- The sizes of the nine intervals, in cells. -/
def size (d : ℕ) : ℕ := [1, 2, 4, 8, 16, 32, 32, 16, 8].getD d 0
/-- Interval `d` fits below the edge `e`. -/
def Fits (v : Fp) (d e : ℕ) : Prop :=
  (if d < 5 then e % (2 * size d) = size d else e % size d = 0) ∧ ∀ j < e, e - size d ≤ j → Free ρ v j
/-- The edge at interval `d`, with 128 in place of 0. -/
def edge (v : Fp) : ℕ → ℕ
  | 0 => top ρ v
  | d + 1 => let e := edge v d - (if Fits ρ v d (edge v d) then size d else 0); if e = 0 then 128 else e
/-- The number of interval `d` among the aligned intervals of its size, if it is taken. -/
def number (v : Fp) (d : ℕ) : Option ℕ := if Fits ρ v d (edge ρ v d) then some (edge ρ v d / size d - 1) else none
/-- Interval `d` holds cell `j`. -/
def Opens (v : Fp) (d : Fin 9) (j : ℕ) : Prop := number ρ v d = some (j / size d)
/-- At both rows the intervals split the admitted cells, so `Verdict.FairSplit` covers them. How many admitted cells they
leave out, which lowers the rate of acceptance, is not stated. -/
def Claim : Prop := ∀ ρ ∈ [Row.small, Row.large], ∃ D : Verdict.Split ρ 9, D.opens = Opens ρ
end Moulin.Intervals
