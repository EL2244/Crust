import Graupel.Proof.Literals.Table
import Moulin.Statement.Sampler
import Rust.MoulinCore.Funs.GaussTables
/-! # The two tables of src/gauss/tables.rs hold the model's entries

The table of width 13.2 is the list of Graupel.Literals.Table. The table of width 4.2 follows in the same way, with
q = exp(-25/882). -/
namespace Refine.MoulinUnaided.Tables
open Finset Graupel Graupel.Literals.Table moulin_core.gauss

/-- The entries of a table as numbers. -/
def wide : List ℕ := tables.WIDE.val.map (·.val)
def small : List ℕ := tables.SMALL.val.map (·.val)
theorem wide_eq (k : ℕ) (h : 1 ≤ k) : wide.getD (k - 1) 0 = Moulin.Sampler.c 13.2 155 16 k := by
  rw [show wide = table by unfold wide tables.WIDE; decide +kernel]; exact table_eq k h

def qlo : ℕ := 0xf8d87badd9d0054ef9d815b9086fb071bebb4b76a4c9a9b9517b6534560849ff
def lows : List ℕ := run down (down qlo qlo) 48 unit qlo
def highs : List ℕ := run up (up (qlo + 1) (qlo + 1)) 48 unit (qlo + 1)
/-- The first 40 terms of the series of q, and the bound on the rest. -/
def head : ℚ := ∑ m ∈ range 40, (-25 / 882) ^ m / m.factorial
def rest : ℚ := (25 / 882) ^ 40 * (41 / ((40 : ℕ).factorial * 40))
theorem series : (qlo : ℚ) ≤ unit * (head - rest) ∧ unit * (head + rest) ≤ (qlo + 1 : ℕ) := by decide +kernel
theorem q_near : |Real.exp (-25 / 882) - head| ≤ rest := by
  have h := Real.exp_bound (x := -25 / 882) (by rw [abs_le]; constructor <;> norm_num) (n := 40) (by norm_num)
  rw [show |(-25 / 882 : ℝ)| = 25 / 882 by rw [abs_of_neg] <;> norm_num] at h
  unfold head rest; push_cast at h ⊢; exact h
theorem q_below : Below qlo (Real.exp (-25 / 882)) := by
  have a : (qlo : ℝ) ≤ unit * (head - rest) := by exact_mod_cast series.1
  exact a.trans (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 q_near).1]) unit_pos.le)
theorem q_above : Above (qlo + 1) (Real.exp (-25 / 882)) := by
  have a : (unit : ℝ) * (head + rest) ≤ (qlo + 1 : ℕ) := by exact_mod_cast series.2
  exact ⟨(Real.exp_pos _).le, (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 q_near).2]) unit_pos.le).trans a⟩
theorem r_eq (k : ℕ) : gaussWeight 4.2 k = Real.exp (-25 / 882) ^ k ^ 2 := by
  rw [gaussWeight, ← Real.exp_nat_mul]; congr 1; push_cast; ring
theorem lows_below (i : ℕ) (hi : i < 48) : Below (lows.getD i 0) (gaussWeight 4.2 (i + 1)) := by
  have := run_holds down_below (down_below _ _ _ _ q_below q_below) 48 0 unit qlo (by simp [Below]) (by simpa using q_below) i hi
  rw [r_eq, lows]; simpa only [Nat.zero_add] using this
theorem highs_above (i : ℕ) (hi : i < 48) : Above (highs.getD i 0) (gaussWeight 4.2 (i + 1)) := by
  have := run_holds up_above (up_above _ _ _ _ q_above q_above) 48 0 unit (qlo + 1) (by simp [Above]) (by simpa using q_above) i hi
  rw [r_eq, highs]; simpa only [Nat.zero_add] using this
def zlo : ℕ := unit + 2 * lows.sum
def zhi : ℕ := unit + 2 * highs.sum
theorem fits : small.length = 48 ∧ ∀ i < 48, small.getD (i + 1) 0 ≤ small.getD i 0 ∧
    gap small i * zhi ≤ 2 ^ 128 * lows.getD i 0 ∧ 2 ^ 128 * highs.getD i 0 < (gap small i + 1) * zlo := by
  unfold small tables.SMALL; decide +kernel
theorem Z_eq : unit * gaussMass 4.2 48 = unit + 2 * ∑ i ∈ range 48, unit * gaussWeight 4.2 (i + 1) := by
  rw [gaussMass, ← mul_sum, range_eq_Ico, sum_Ico_add' (gaussWeight 4.2) 0 48 1]
  rw [show Ico (0 + 1) (48 + 1) = Icc 1 48 from rfl]; ring
theorem zlo_below : Below zlo (gaussMass 4.2 48) := by
  rw [Below, Z_eq, zlo, sum_getD, show lows.length = 48 from run_length ..]
  push_cast; gcongr with i hi; exact lows_below i (mem_range.1 hi)
theorem zhi_above : unit * gaussMass 4.2 48 ≤ zhi := by
  rw [Z_eq, zhi, sum_getD, show highs.length = 48 from run_length ..]
  push_cast; gcongr with i hi; exact (highs_above i (mem_range.1 hi)).2
theorem m_eq (i : ℕ) (hi : i < 48) : tableCount 4.2 48 16 (i + 1) = gap small i := by
  obtain ⟨-, a, b⟩ := fits.2 i hi
  have a' : (gap small i : ℝ) * zhi ≤ 2 ^ 128 * lows.getD i 0 := by exact_mod_cast a
  have b' : (2 : ℝ) ^ 128 * highs.getD i 0 < (gap small i + 1) * zlo := by exact_mod_cast b
  have l : (lows.getD i 0 : ℝ) ≤ _ := lows_below i hi
  have h := highs_above i hi
  have zl : (zlo : ℝ) ≤ _ := zlo_below
  have zh := zhi_above
  have z : 0 < gaussMass 4.2 48 := by unfold gaussMass gaussWeight; positivity
  have u := unit_pos
  have g : (0 : ℝ) ≤ gap small i := Nat.cast_nonneg _
  rw [tableCount, show (256 : ℝ) ^ 16 = 2 ^ 128 by norm_num,
    Nat.floor_eq_iff (div_nonneg (mul_nonneg (by positivity) h.1) z.le), le_div_iff₀ z, div_lt_iff₀ z]
  generalize gaussWeight 4.2 (i + 1) = r at l h
  generalize gaussMass 4.2 48 = Z at zl zh z
  generalize (gap small i : ℝ) = d at a' b' g
  constructor
  · refine le_of_mul_le_mul_left ?_ u
    calc (unit : ℝ) * (d * Z) = d * (unit * Z) := by ring
      _ ≤ d * zhi := by gcongr
      _ ≤ 2 ^ 128 * (unit * r) := a'.trans (by gcongr)
      _ = _ := by ring
  · refine lt_of_mul_lt_mul_left ?_ u.le
    calc (unit : ℝ) * (2 ^ 128 * r) = 2 ^ 128 * (unit * r) := by ring
      _ ≤ 2 ^ 128 * (highs.getD i 0 : ℝ) := by gcongr; exact h.2
      _ < (d + 1) * (unit * Z) := b'.trans_le (by gcongr)
      _ = _ := by ring
theorem c_from : ∀ n i, i + n = 48 → tableEntry 4.2 48 16 (i + 1) = small.getD i 0
  | 0, i, h => by rw [List.getD_eq_default _ _ (by rw [fits.1]; omega), tableEntry, Icc_eq_empty (by omega), sum_empty]
  | n + 1, i, h => by
    have f := (fits.2 i (by omega)).1
    rw [c_step _ _ _ _ (by omega), m_eq i (by omega), c_from n (i + 1) (by omega), gap]; omega
theorem small_eq (k : ℕ) (h : 1 ≤ k) : small.getD (k - 1) 0 = Moulin.Sampler.c 4.2 48 16 k := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  by_cases c : i ≤ 48
  · exact (c_from (48 - i) i (by omega)).symm
  · rw [List.getD_eq_default _ _ (by rw [fits.1]; omega), Moulin.Sampler.c, Icc_eq_empty (by omega), sum_empty]
end Refine.MoulinUnaided.Tables
