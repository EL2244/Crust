import Aggregate.Flat.Statement.Rounds

/-! # The circuit reads no word of `z` -/

namespace Aggregate.Flat.Live
open Aggregate.Circuit.Rounds.Circ

/-- The expression reads no word of `z`. -/
def far (e : WordExpr) : Bool := e.terms.all fun
  | .rot j _ _ => j < 7168 || 7568 ≤ j
  | .spread j _ _ => j < 7168 || 7568 ≤ j
theorem far_units : (circuit.units.all fun u => u.t0 + u.rc.length ≤ 256 &&
    (List.finRange 25).all fun l => far (u.input l)) = true := by decide +kernel
/-- The six expressions of a row. -/
def farRow (g : GenRow) : Bool := far g.a1 && far g.b1 && far g.c1 && far g.a2 && far g.b2 && far g.c2
theorem far₀ : (circuit.genRows.take 130).all farRow = true := by decide +kernel
theorem far₁ : ((circuit.genRows.drop 130).take 130).all farRow = true := by decide +kernel
theorem far₂ : (((circuit.genRows.drop 130).drop 130).take 130).all farRow = true := by decide +kernel
theorem far₃ : (((circuit.genRows.drop 130).drop 130).drop 130).all farRow = true := by decide +kernel
theorem far_rows : circuit.genRows.all farRow = true := by
  have split (l : List GenRow) (a : (l.take 130).all farRow = true) (b : (l.drop 130).all farRow = true) :
    l.all farRow = true := by rw [← List.take_append_drop 130 l, List.all_append, a, b]; rfl
  exact split _ far₀ (split _ far₁ (split _ far₂ far₃))

end Aggregate.Flat.Live
