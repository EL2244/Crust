import Refine.Pingo.Statement.Shape
import Refine.Pingo.Proof.Score.Pins
import Pingo.Squares.Proof.Shape
/-! # The constants of the key check -/
noncomputable section
namespace Refine.Pingo
open Real _root_.Pingo _root_.Pingo.Squares _root_.Pingo.Coin
namespace Sh

def vLo : ℚ := 2 ^ 14 / Pins.hi
def vHi : ℚ := 2 ^ 14 / Pins.lo
theorem varpi_mem : (vLo : ℝ) ≤ varpi ∧ varpi ≤ vHi := by
  have p := Pins.lo_pos
  obtain ⟨a, b⟩ := Pins.delta_mem
  unfold vLo vHi varpi; push_cast
  exact ⟨div_le_div_of_nonneg_left (by positivity) (by linarith) b, div_le_div_of_nonneg_left (by positivity) p a⟩
theorem vLo_pos : (0 : ℝ) ≤ vLo := by have : 0 ≤ vLo := by decide +kernel
                                      exact_mod_cast this
theorem ceil_of {x : ℝ} {a b : ℚ} {N : ℤ} (ha : (a : ℝ) ≤ x) (hb : x ≤ b) (h : (N : ℚ) - 1 < a ∧ b ≤ N) : ⌈x⌉ = N := by
  have h1 : (((N : ℚ) - 1 : ℚ) : ℝ) < a := by exact_mod_cast h.1
  have h2 : (b : ℝ) ≤ ((N : ℚ) : ℝ) := by exact_mod_cast h.2
  push_cast at h1 h2
  rw [Int.ceil_eq_iff]; constructor <;> linarith
theorem least_eq : ⌈2 ^ 22 * varpi⌉ = 25380159564675 :=
  ceil_of (a := 2 ^ 22 * vLo) (b := 2 ^ 22 * vHi) (by push_cast; linarith [varpi_mem.1]) (by push_cast; linarith [varpi_mem.2]) (by decide +kernel)
theorem unit_eq : round (2 ^ 96 * varpi) = 479417659432418521236688814732512927 :=
  Pins.round_of (a := 2 ^ 96 * vLo) (b := 2 ^ 96 * vHi) (by push_cast; linarith [varpi_mem.1]) (by push_cast; linarith [varpi_mem.2])
    (by decide +kernel)
/-- The value that cover computes. -/
def square : ℤ := (2 ^ 117 * 2 ^ 117 : ℤ).tdiv (Glaze.rounded (58966440806378323534486035691038621100 * 58966440806378323534486035691038621100) 126)
def partOf (r : Row) : Bool := decide (44783648 * variance r true ≤ 1440000 * variance r false)
def floorOf (p : Bool) : ℤ := if p then 1440000 else 44783648
def coverOf (r : Row) : ℤ := (square * variance r (partOf r)).tdiv (variance r (partOf r) - floorOf (partOf r)) / 2 ^ 64 + 1
def reserveQ (r : Row) : ℚ := max (1200 ^ 2 / variance r true) (32 * 1183 ^ 2 / variance r false)
theorem cover_rows : ∀ r ∈ rows.take 10, reserveQ r < 1 ∧ ((coverOf r : ℚ) - 1 < vLo ^ 2 / (1 - reserveQ r) ∧ vHi ^ 2 / (1 - reserveQ r) ≤ coverOf r) ∧
    0 ≤ coverOf r ∧ coverOf r ≤ 2 ^ 46 ∧ floorOf (partOf r) < variance r (partOf r) ∧
    |(square * variance r (partOf r)).tdiv (variance r (partOf r) - floorOf (partOf r))| < 2 ^ 126 := by decide +kernel
theorem cover_eq {r : Row} (h : r ∈ rows.take 10) : ⌈varpi ^ 2 / (1 - reserve r)⌉ = coverOf r := by
  obtain ⟨a, b, -⟩ := cover_rows r h
  have e : reserve r = (reserveQ r : ℝ) := by unfold reserve reserveQ; push_cast; rfl
  have a : (0 : ℝ) < 1 - reserveQ r := by have : ((reserveQ r : ℚ) : ℝ) < (1 : ℚ) := by exact_mod_cast a
                                          push_cast at this; linarith
  refine ceil_of ?_ ?_ b <;> rw [e] <;> push_cast
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ vLo_pos varpi_mem.1 2) a.le
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ varpi_pos.le varpi_mem.2 2) a.le
/-- The numbers of a row. -/
theorem row_facts : ∀ r ∈ rows.take 10, 1024 ≤ scaleOf r ∧ scaleOf r ≤ 2580480 ∧ 8 * 20971520 ≤ variance r false ∧ 8 * 1572864 ≤ variance r true ∧
    variance r false ≤ 2 ^ 33 ∧ variance r true ≤ variance r false ∧ r.Bt < 2 ^ 19 ∧ scaleOf r ^ 2 * variance r false ≤ 73600000000 ^ 2 ∧
    ∀ p, 4 * (Rime.Lemmas.Sampler.bound (variance r p).toNat 1 : ℤ) ^ 2 ≤ 625 * variance r p := by decide +kernel
end Sh

end Refine.Pingo
