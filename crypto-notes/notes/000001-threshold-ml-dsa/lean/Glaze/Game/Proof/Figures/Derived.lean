import Glaze.Game.Statement.Figures
import Glaze.Proof.CombTable
/-! # The numbers that the rows derive, and rational bounds on them -/
noncomputable section
namespace Glaze.Game.Qty
open Real

/-- Rational bounds on `ln 2`. -/
def lnLo : ℚ := 0.6931471805599453094
def lnHi : ℚ := 0.69314718055994530943

theorem log_two_mem : (lnLo : ℝ) ≤ log 2 ∧ log 2 ≤ lnHi := by
  have := abs_le.1 Proof.Table.log_two_near
  simp only [Proof.Table.lnTwo, Proof.Table.sc] at this
  rw [lnLo, lnHi]
  push_cast at this ⊢
  constructor <;> linarith [this.1, this.2]
theorem lnLo_pos : (0 : ℝ) < lnLo := by rw [lnLo]; norm_num
theorem log_two_pos : 0 < log 2 := log_pos one_lt_two

theorem unit_pos : 0 < unit := div_pos log_two_pos (by norm_num)
theorem unit_mem : 1.6811031 / 10 ^ 12 ≤ unit ∧ unit ≤ 1.6811032 / 10 ^ 12 := by
  rw [unit, le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]
theorem slack_mem : 0.00359999999 ≤ slack * unit ∧ slack * unit ≤ 0.0036 := by
  rw [unit, slack, ← mul_div_assoc, le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
  have := log_two_mem
  rw [lnLo, lnHi] at this
  push_cast at this ⊢
  constructor <;> linarith [this.1, this.2]
/-- A value in units is within half a unit of the value in nats. -/
theorem units_near (x : ℝ) : |units x * unit - x| ≤ unit / 2 := by
  have := abs_sub_round (x / unit)
  rw [abs_sub_comm, units, show x - round (x / unit) * unit = (x / unit - round (x / unit)) * unit by
    rw [sub_mul, div_mul_cancel₀ _ unit_pos.ne'], abs_mul, abs_of_pos unit_pos]
  nlinarith [unit_pos]

theorem floor_between {x : ℝ} {a b : ℚ} (h : a ≤ x) (h' : x ≤ b) (e : ⌊b⌋ = ⌊a⌋) : ⌊x⌋ = ⌊a⌋ :=
  le_antisymm ((Int.floor_le_floor h').trans_eq ((Rat.floor_cast b).trans e)) ((Rat.floor_cast a).symm.trans_le (Int.floor_le_floor h))
theorem round_between {x : ℝ} {a b : ℚ} (h : a ≤ x) (h' : x ≤ b) (e : ⌊b + 1 / 2⌋ = ⌊a + 1 / 2⌋) : round x = ⌊a + 1 / 2⌋ := by
  rw [round_eq]; refine floor_between ?_ ?_ e <;> push_cast <;> linarith

/-- `b`, `B`, `B²/2` in units and a value in units, with a rational `l` in the place of `ln 2`. -/
def bAt (ρ : Row) (l : ℚ) : ℤ := ⌊9 ^ 6 * 6 / (ρ.m₀ * l) * ρ.bt / 1000⌋
def lenAt (ρ : Row) (l : ℚ) : ℚ := bAt ρ lnHi * ρ.m₀ / (9 ^ 6 * 6) * l
def halfAt (ρ : Row) (l : ℚ) : ℤ := ⌊(bAt ρ lnHi * ρ.m₀ / (9 ^ 6 * 6)) ^ 2 * (3 * 2 ^ 36) * l + 1 / 2⌋
def unitsAt (x l : ℚ) : ℤ := ⌊x * (3 * 2 ^ 37) / l + 1 / 2⌋

theorem rows_agree : ∀ ρ ∈ rows, 0 < ρ.m₀ ∧ 0 < bAt ρ lnHi ∧ bAt ρ lnLo = bAt ρ lnHi ∧ halfAt ρ lnHi = halfAt ρ lnLo ∧
    unitsAt (ρ.level / 100) lnLo = unitsAt (ρ.level / 100) lnHi := by decide +kernel

theorem units_eq {x : ℚ} (h : 0 ≤ x) (e : unitsAt x lnLo = unitsAt x lnHi) : units x = unitsAt x lnHi := by
  have x0 : (0 : ℝ) ≤ x := Rat.cast_nonneg.2 h
  have := lnLo_pos; have := log_two_pos
  rw [units, unit, div_div_eq_mul_div]
  refine round_between ?_ ?_ e <;> push_cast <;> gcongr
  exacts [log_two_mem.2, log_two_mem.1]

variable {ρ : Row}
theorem b_eq (h : ρ ∈ rows) : ρ.b = bAt ρ lnHi := by
  obtain ⟨m, -, e, -⟩ := rows_agree ρ h
  have m : (0 : ℝ) < ρ.m₀ := Nat.cast_pos.2 m
  have := lnLo_pos; have := log_two_pos
  rw [Row.b, Row.scale]
  refine floor_between ?_ ?_ e <;> push_cast <;> gcongr
  exacts [log_two_mem.2, log_two_mem.1]
theorem B_eq (ρ : Row) : ρ.B = ρ.b * ρ.m₀ / (9 ^ 6 * 6) * log 2 := by
  rw [Row.B, Row.scale, div_div_eq_mul_div]; ring
/-- **Rational bounds on `B`**, which differ by less than `10⁻²⁰`. -/
theorem B_mem (h : ρ ∈ rows) : (lenAt ρ lnLo : ℝ) ≤ ρ.B ∧ ρ.B ≤ lenAt ρ lnHi := by
  have b : (0 : ℝ) < bAt ρ lnHi := Int.cast_pos.2 (rows_agree ρ h).2.1
  rw [B_eq, b_eq h, lenAt, lenAt]
  push_cast
  constructor <;> gcongr
  exacts [log_two_mem.1, log_two_mem.2]
theorem len_near : ∀ ρ ∈ rows, (ρ.bt : ℚ) / 1000 - 1.4 / 10 ^ 6 ≤ lenAt ρ lnLo ∧ lenAt ρ lnHi ≤ ρ.bt / 1000 ∧
    89 ≤ ρ.bt ∧ ρ.bt ≤ 157 ∧ 7 ≤ ρ.m₀ ∧ ρ.m₀ ≤ 12 := by decide +kernel
/-- `B` lies just below its value in thousandths. -/
theorem B_near (h : ρ ∈ rows) : (ρ.bt : ℝ) / 1000 - 1.4 / 10 ^ 6 ≤ ρ.B ∧ ρ.B ≤ ρ.bt / 1000 := by
  obtain ⟨a, b, -⟩ := len_near ρ h
  have a := (Rat.cast_le (K := ℝ)).2 a
  have b := (Rat.cast_le (K := ℝ)).2 b
  push_cast at a b
  exact ⟨a.trans (B_mem h).1, (B_mem h).2.trans b⟩
theorem B_range (h : ρ ∈ rows) : 0.0889986 ≤ ρ.B ∧ ρ.B ≤ 0.157 := by
  obtain ⟨-, -, a, b, -⟩ := len_near ρ h
  have a : (89 : ℝ) ≤ ρ.bt := by exact_mod_cast a
  have b : (ρ.bt : ℝ) ≤ 157 := by exact_mod_cast b
  constructor <;> linarith [(B_near h).1, (B_near h).2]
/-- One step of the relation on the real scale. -/
theorem step_eq (ρ : Row) : ρ.m₀ * unit / 9 ^ 6 = 1 / (2 ^ 36 * ρ.scale) := by
  rw [Row.scale, unit, ← mul_div_assoc (2 ^ 36 : ℝ), one_div_div]; ring

theorem half_eq (h : ρ ∈ rows) : ρ.half = halfAt ρ lnLo := by
  have := log_two_pos
  have e : ρ.B ^ 2 / 2 / unit = (bAt ρ lnHi * ρ.m₀ / (9 ^ 6 * 6)) ^ 2 * (3 * 2 ^ 36) * log 2 := by
    rw [B_eq, b_eq h, unit]; field_simp
  rw [Row.half, units, e]
  refine round_between ?_ ?_ (rows_agree ρ h).2.2.2.1 <;> push_cast <;> gcongr
  exacts [log_two_mem.1, log_two_mem.2]
theorem start_eq (h : ρ ∈ rows) : ρ.start = unitsAt (ρ.level / 100) lnHi := by
  rw [← units_eq (by positivity) (rows_agree ρ h).2.2.2.2, Row.start]; push_cast; rfl
theorem window_eq : Row.window = 2081966214290 := by
  have := units_eq (x := 3.5) (by norm_num) (by decide +kernel)
  rw [show unitsAt 3.5 lnHi = 2081966214290 by decide +kernel, Rat.cast_ofScientific] at this
  exact this

/-- **The integer programs give the roundings.** -/
theorem derived : Derived := by
  refine ⟨?_, window_eq⟩
  rw [List.map_congr_left fun ρ h => show _ = (ρ.m₀, bAt ρ lnHi, halfAt ρ lnLo, unitsAt (ρ.level / 100) lnHi) by
    rw [b_eq h, half_eq h, start_eq h]]
  decide +kernel

end Glaze.Game.Qty
