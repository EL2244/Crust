import Refine.Pingo.Proof.Shape.Consts
import Refine.PingoHelped.Statement.Shape
import Refine.PingoHelped.Proof.Low.Rows
/-! # The constants of the key check -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Real _root_.Pingo _root_.Pingo.Squares _root_.Pingo.Coin
namespace Sh
open Refine.Pingo.Sh

theorem cover_rows : ∀ r ∈ PingoHelped.rows, reserveQ r < 1 ∧ ((coverOf r : ℚ) - 1 < vLo ^ 2 / (1 - reserveQ r) ∧ vHi ^ 2 / (1 - reserveQ r) ≤ coverOf r) ∧
    0 ≤ coverOf r ∧ coverOf r ≤ 2 ^ 46 ∧ floorOf (partOf r) < variance r (partOf r) ∧
    |(square * variance r (partOf r)).tdiv (variance r (partOf r) - floorOf (partOf r))| < 2 ^ 126 := by decide +kernel
theorem cover_eq {r : Row} (h : r ∈ PingoHelped.rows) : ⌈varpi ^ 2 / (1 - reserve r)⌉ = coverOf r := by
  obtain ⟨a, b, -⟩ := cover_rows r h
  have e : reserve r = (reserveQ r : ℝ) := by unfold reserve reserveQ; push_cast; rfl
  have a : (0 : ℝ) < 1 - reserveQ r := by have : ((reserveQ r : ℚ) : ℝ) < (1 : ℚ) := by exact_mod_cast a
                                          push_cast at this; linarith
  refine ceil_of ?_ ?_ b <;> rw [e] <;> push_cast
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ vLo_pos varpi_mem.1 2) a.le
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ varpi_pos.le varpi_mem.2 2) a.le
/-- A scale in its range. -/
class Sc where (E : ℤ) (ok : Scale E)
/-- The numbers of a row. -/
theorem row_facts [Sc] : ∀ r ∈ PingoHelped.rows, 2 ≤ Sc.E ∧ Sc.E ≤ 65536 ∧ 8 * 20971520 ≤ variance r false ∧ 8 * 1572864 ≤ variance r true ∧
    variance r false ≤ 2 ^ 33 ∧ variance r true ≤ variance r false ∧ r.Bt < 2 ^ 20 ∧
    ∀ p, 4 * (Rime.Lemmas.Sampler.bound (variance r p).toNat 1 : ℤ) ^ 2 ≤ 625 * variance r p := fun r h =>
  ⟨Sc.ok.1, Sc.ok.2, (by decide +kernel : ∀ r ∈ PingoHelped.rows, 8 * 20971520 ≤ variance r false ∧ 8 * 1572864 ≤ variance r true ∧
    variance r false ≤ 2 ^ 33 ∧ variance r true ≤ variance r false ∧ r.Bt < 2 ^ 20 ∧
    ∀ p, 4 * (Rime.Lemmas.Sampler.bound (variance r p).toNat 1 : ℤ) ^ 2 ≤ 625 * variance r p) r h⟩
theorem widths : ∀ r ∈ PingoHelped.rows, 64 * 1183 ^ 2 ≤ r.dev1 ^ 2 / r.active ∧ 2 * 1200 ^ 2 + 5592406 ≤ r.dev2 ^ 2 / r.active ∧
    r.dev1 ^ 2 / r.active ≤ 4408333333 ∧ r.Bt ≤ 720000 := by decide +kernel
theorem rows_wide : ∀ r ∈ PingoHelped.rows, Wide r ∧ ∀ p, variance r p ≤ 2 ^ 64 := by unfold Wide; decide +kernel
end Sh

end Refine.PingoHelped
