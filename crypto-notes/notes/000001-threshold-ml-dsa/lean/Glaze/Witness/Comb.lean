import Glaze.Main

/-! # Glaze: the comb at the size of `proofs/glaze.md`

The premises of `Comb` are a table of at least one entry and a dither that is not zero. At that size, a table of
128 entries and the least dither `D₀ = 0.016`, the lemma gives the form of the density for every table; its bound is then
the sum `ε(D₀)` of the table's own coefficients, which `CombFigures` bounds for the comb in use. -/
noncomputable section
namespace Glaze.Witness
open Glaze

example (table : Fin 128 → ℝ) : ∃ e : ℝ → ℝ, ∀ x, combDensity 128 table (16 / 1000) x =
    level table * Real.exp (-x) * (1 + e x) ∧ |e x| ≤ ripple table (16 / 1000) :=
  comb' 128 table (16 / 1000) (by norm_num) (by norm_num)

end Glaze.Witness
