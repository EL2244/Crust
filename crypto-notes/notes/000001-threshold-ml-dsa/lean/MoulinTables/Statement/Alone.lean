import MoulinTables.Statement.Test

/-! # Row 3s: the tables of row 2s at the margin of three rounds

Row 3s of proofs/frazil-alone.md takes tables, steps, cells and level from row 2s, and the modulus `P` and the margin from three rounds. Its gap is smaller than in two rounds,
so its far end lies further out than `TableBounds` reads it. No signer's game is stated on this row. -/
noncomputable section
namespace MoulinTables.Alone
open Common
open MoulinCores (bits)

/-- `Λ'/L` for `n₀ = m + 1` seeds, as `MoulinTables.lead` with the level and the circle of row 2s. -/
def lead (m : ℕ) : ℝ := ⌈2 ^ 40 * (Row.twoSmall.level / Row.twoSmall.circle + 10.9 * √(m + 1) / 2 ^ 22 + 25 * (m + 2) / prime)⌉ / 2 ^ 40
/-- `ω₀`: one cell and twice the margin. -/
def widest (m : ℕ) : ℝ := Row.twoSmall.circle / 32 + 2 * (Row.twoSmall.circle * lead m - Row.twoSmall.level)

/-- **The far end on row 3s.** For all numbers of seeds `ω₀` meets the premise of `TableBounds`, and the far end has a chance of at most `2^-175`. Twice this at `2^65` attempts is `2^-109`. -/
def FarEnd : Prop := (∀ m, m + 1 ≤ mostSeeds → widest m ≤ Row.twoSmall.mostWide ∧ ∀ ν, ShortShift ν →
    Row.twoSmall.table.toOuterMeasure {x | logRatio .twoSmall ν x < -Row.twoSmall.farEnd (widest m)} ≤ .ofReal (bits 175)) ∧
  2 * 2 ^ 65 * bits 175 = bits 109

end MoulinTables.Alone
