import Ogive.Proof.Plan.Grid
import RimeCapped.Proof.Rows.GridNum
/-! # The normalisers of the rows on a grid -/
namespace Ogive.Ints
open Real Common
open Rime.Constants (ec eps)
open RimeCapped (normaliser)
open RimeCapped.Rows (wave lattice invUp invDown normaliser_le_lattice le_invUp invDown_le normaliser_nonneg)
namespace OnGrids

/-- The bound on the chance to keep a draw, and a bound on the share that one place keeps. -/
def level (ρ : Row) : ℚ := if ρ.L = 22 then 1 / 4 else if ρ.L = 24 then 11 / 20 else if ρ.V = 133300000 then 4 / 5 else 7 / 10
def least (ρ : Row) : ℚ :=
  (if ρ.L = 22 then 99914 else if ρ.L = 24 then 99966 else if ρ.V = 133300000 then 99989 else 99982) / 100000
/-- The lattice bound on the normaliser stays 2^-21 under the bound that c names, and a place keeps its share. -/
def Margin (ρ : Row) : Prop := ρ.L = 0 ∨ 0 < ρ.V ∧ 0 < ρ.c ∧ 16 * ρ.L * ρ.step + 1 = 8380417 ∧ ρ.L ∣ 523776 ∧ wave ρ.step ρ.V < 1 ∧
  lattice ρ.step ρ.V / ρ.step * invUp ρ.c ρ.V ≤ 1 - 1 / 2 ^ 21 ∧ 0 ≤ least ρ ∧ least ρ ≤ 16 * ρ.L / 8380417 * invDown ρ.c ρ.V ∧
  1001 / 1000 * level ρ ≤ least ρ ^ 1536
instance (ρ : Row) : Decidable (Margin ρ) := by unfold Margin; infer_instance
theorem margins : ∀ ρ ∈ rows, Margin ρ := by decide +kernel

variable {ρ : Row} (h : ρ ∈ rows) (hL : ρ.L ≠ 0)
include h hL
theorem turn : 16 * ρ.L * ρ.step + 1 = q := ((margins ρ h).resolve_left hL).2.2.1
theorem V_pos : (0 : ℝ) < ρ.V := by exact_mod_cast ((margins ρ h).resolve_left hL).1
theorem c_pos : (0 : ℝ) < ρ.c := by exact_mod_cast ((margins ρ h).resolve_left hL).2.1
theorem norm_pos : 0 < ρ.norm := by
  have := V_pos h hL; have := c_pos h hL
  unfold Row.norm; positivity
theorem normaliser_div_le (a : ℝ) : normaliser ρ.step ρ.V a / ρ.norm ≤ 1 - 1 / 2 ^ 21 := by
  obtain ⟨hv, -, t, -, hw, m, -⟩ := (margins ρ h).resolve_left hL
  have hv' : (0 : ℚ) < ρ.V := by exact_mod_cast hv
  have d0 : 0 < ρ.step := Nat.pos_of_ne_zero fun z => by rw [z] at t; cases t
  have n := normaliser_le_lattice d0 ⟨16 * ρ.L, by rw [← turn h hL, Nat.add_sub_cancel, mul_comm]⟩ hv' hw a
  have u := le_invUp ρ.c hv'
  rw [← Rat.cast_le (K := ℝ)] at m
  push_cast at m n u
  rw [Row.norm, div_div_eq_mul_div, mul_div_assoc]
  exact (mul_le_mul n u (div_nonneg (mul_nonneg ρ.c.cast_nonneg (sqrt_nonneg _)) (by norm_num)) ((normaliser_nonneg _ _ a).trans n)).trans m
theorem level_le : (level ρ : ℝ) * (1001 / 1000) ≤ (16 * ρ.L / (q * ρ.norm)) ^ 1536 := by
  obtain ⟨hv, -, -, -, -, -, l0, l1, l2⟩ := (margins ρ h).resolve_left hL
  have d := invDown_le ρ.c (show (0 : ℚ) < ρ.V by exact_mod_cast hv)
  rw [← Rat.cast_le (K := ℝ)] at l0 l1 l2
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, mul_comm] at l2
  push_cast at l0 l1 d
  refine l2.trans (pow_le_pow_left₀ l0 (l1.trans ?_) _)
  rw [Row.norm, ← div_div, div_div_eq_mul_div, mul_div_assoc _ _ (2 ^ 64 : ℝ), show ((q : ℕ) : ℝ) = 8380417 by norm_num [q]]
  exact mul_le_mul_of_nonneg_left d (div_nonneg (mul_nonneg (by norm_num) ρ.L.cast_nonneg) (by norm_num))
omit h hL
end OnGrids
open OnGrids

theorem often : Often := fun ρ h hL => by
  have e0 : 0 < ec := by unfold ec eps; norm_num
  have e1 : ec ≤ 1001 / 1000 := by unfold ec eps; norm_num
  have l : (if ρ.L = 22 then 0.25 else if ρ.L = 24 then 0.55 else if ρ.V = 133300000 then 0.8 else 0.7 : ℝ) = level ρ := by
    unfold level; split_ifs <;> norm_num
  have l0 : (0 : ℝ) ≤ level ρ := by rw [← l]; split_ifs <;> norm_num
  rw [l, le_div_iff₀ e0]
  exact (mul_le_mul_of_nonneg_left e1 l0).trans (level_le h hL)
theorem allGridded : AllGridded := fun ρ h => by
  by_cases hL : ρ.L = 0
  · exact .inl hL
  refine .inr ⟨((margins ρ h).resolve_left hL).2.2.2.1, fun a => ?_, le_trans ?_ (level_le h hL)⟩
  · exact (div_le_one (norm_pos h hL)).1 ((normaliser_div_le h hL a).trans (by norm_num))
  · unfold level; split_ifs <;> norm_num
end Ogive.Ints
