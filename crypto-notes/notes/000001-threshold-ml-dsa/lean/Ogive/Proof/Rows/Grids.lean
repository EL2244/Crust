import Ogive.Proof.Integers.Points
import Ogive.Proof.Integers.Digits
import Ogive.Proof.Rows.Gridded
/-! # Round on the eight rows with a grid -/
noncomputable section
namespace Ogive.Ints
open Classical Common
open RimeCapped (dens)
open Round Points
namespace OnGrids

/-- Sized, at a rational constant. -/
def SizedAt (γ : Grid) (κ : ℚ) : Prop :=
  (2 ≤ γ.h ∧ γ.h ≤ 9 ∧ 2 * γ.h ≤ γ.N ∧ 16 ≤ γ.D ∧ γ.D < 2 ^ 15 ∧ 2 ^ 63 ≤ γ.c ∧ 25 * γ.c ≤ 16 * 2 ^ 64) ∧
  (κ * 2 ^ 155 - 1 ≤ γ.KAP ∧ γ.KAP ≤ κ * 2 ^ 155) ∧
  1 ≤ κ * γ.D ^ 2 ∧ κ * (γ.D + 2) ^ 2 ≤ 32 / 25 ∧ κ * (2 * (γ.h + 1) * γ.D + 3) ≤ 1 / 2 ^ 9 ∧ 145 / 2 ≤ κ * (γ.h * γ.D) ^ 2
instance (γ κ) : Decidable (SizedAt γ κ) := by unfold SizedAt; infer_instance
theorem SizedAt.sized {γ : Grid} {κ : ℚ} (h : SizedAt γ κ) : Sized γ κ := by
  obtain ⟨s, ⟨a, b⟩, c, d, e, f⟩ := h
  rw [← Rat.cast_le (K := ℝ)] at a b c d e f
  push_cast at a b c d e f
  exact ⟨s, ⟨a, b⟩, c, d.trans (by norm_num), e, le_trans (by norm_num) f⟩
theorem checks : ∀ ρ ∈ rows, ρ.L = 0 ∨ SizedAt ρ.grid (1 / (2 * ρ.V)) ∧ ρ.reach = if ρ.L = 32 then 9 else 8 := by decide +kernel

variable {ρ : Row} (h : ρ ∈ rows) (hL : ρ.L ≠ 0)
include h hL
theorem sized : Sized ρ.grid (1 / (2 * ρ.V)) := by simpa using ((checks ρ h).resolve_left hL).1.sized
theorem weight_eq (A : ℕ) (k : ℤ) : weight ρ.grid (1 / (2 * ρ.V)) A k = dens ρ.V (ρ.grid.point k - A) / ρ.norm :=
  (dens_div (V_pos h hL) (c_pos h hL) _).symm
theorem spare : Spare ρ.grid (1 / (2 * ρ.V)) := fun A => by
  simp only [weight_eq h hL]
  rw [tsum_dens (γ := ρ.grid) (turn h hL) (V_pos h hL) (norm_pos h hL)]
  exact ENNReal.ofReal_le_ofReal (normaliser_div_le h hL _)
theorem centre_lt (u : Fq) : u.val < ρ.grid.N * ρ.grid.D + 1 := u.val_lt.trans_eq (turn h hL).symm
theorem rounds (near : RoundNear) : ρ.Rounds := fun u => by
  have e := map_roundTo (γ := ρ.grid) (turn h hL) (spare_le_one (spare h hL) u.val) u fun k => congrArg _ (weight_eq h hL _ k)
  have l : ρ.roundAt u <$> unif _ = Option.map (ρ.grid.point · - u.val) <$> law ρ.grid u.val := by
    rw [law, ← comp_map]
    exact Digits.map_le (n := 14) (by norm_num) fun U => (ρ.grid.round u.val U).map (ρ.grid.point · - u.val)
  obtain ⟨a, b⟩ := near _ _ (sized h hL) (spare h hL) _ (centre_lt h hL u)
  rw [l, show ρ.step = ρ.grid.D from rfl, ← e]
  exact ⟨a, (renyi_map (by norm_num) _ _ _).trans b⟩
theorem lands : ρ.Lands := fun u U k e => by
  have t : ρ.grid.N * ρ.grid.D + 1 = q := turn h hL
  obtain ⟨n0, d0⟩ := pos t
  obtain ⟨j, -, hj, v⟩ := val_point t k
  refine ⟨short n0 d0 (by have := (sized h hL).sizes.2.2.1; omega) (centre_lt h hL u) (round_window e), (onGrid_iff t _).2 ⟨k, rfl⟩, ?_⟩
  rw [v, show ρ.step = ρ.grid.D from rfl, Nat.mul_div_cancel _ d0, ← hj]
  rfl
omit h hL

/-- The point at or below the centre has a large weight. -/
theorem first_pos {γ : Grid} {κ : ℝ} (F : Sized γ κ) {A : ℕ} (hA : A < γ.N * γ.D + 1) : 1 / 16 ≤ weight γ κ A (nth γ A 0) := by
  obtain ⟨⟨s1, -, s3, s4, -, hc, -⟩, -, w1, w2, -⟩ := F
  have hN : 0 < γ.N := by omega
  have lo := below_le (A := A) hN
  have hi := le_above hN (by omega) hA
  have a := point_le hN (show (γ.below A : ℤ) + 1 ≤ γ.below A + γ.N by omega)
  have k0 : 0 ≤ κ := by by_contra c; nlinarith [sq_nonneg (γ.D : ℝ)]
  have z : |γ.point (γ.below A) - A| ≤ γ.D + 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have z' : |(γ.point (γ.below A) : ℝ) - A| ≤ γ.D + 2 := by exact_mod_cast z
  have sq : ((γ.point (γ.below A) : ℝ) - A) ^ 2 ≤ (γ.D + 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) z' 2
  have c : (1 : ℝ) / 2 ≤ γ.c / 2 ^ 64 := by
    have : (2 ^ 63 : ℝ) ≤ γ.c := by exact_mod_cast hc
    rw [le_div_iff₀ (by positivity)]; linarith
  have e : 1 / 8 ≤ Real.exp (-1.28) := by
    rw [show (-1.28 : ℝ) = -0.64 + -0.64 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp (-0.64)]
  rw [weight, nth, if_pos (by omega), Nat.cast_zero, sub_zero]
  calc (1 : ℝ) / 16 = 1 / 2 * (1 / 8) := by norm_num
    _ ≤ _ := mul_le_mul c (e.trans (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left sq k0]))) (by norm_num) (by positivity)
theorem round_zero (W : Weights) {γ : Grid} {κ : ℝ} (F : Sized γ κ) {A : ℕ} (hA : A < γ.N * γ.D + 1) : (γ.round A 0).isSome := by
  have h0 : 0 < 2 * γ.h := by have := F.sizes.1; omega
  have a := ((W γ κ F A hA).2 0 h0).1
  have b := first_pos F hA
  have c : (0 : ℝ) < ((γ.weights A)[0]! : ℕ) := pos_of_mul_pos_left (b := (2 ^ 112)⁻¹) (by rw [← div_eq_mul_inv]; nlinarith) (by positivity)
  have p : passed (γ.weights A) (2 * γ.h) 0 = 0 := (passed_eq h0).2 ⟨by simp, by rw [take_succ_sum]; simpa using c⟩
  rw [round_passed, p, if_neg h0.ne]
  rfl
end OnGrids
open OnGrids

theorem toGrids : ToGrids := fun W H => ⟨fun ρ h => ⟨allGridded ρ h, fun hL =>
    ⟨H ρ h hL, ((checks ρ h).resolve_left hL).2, rounds h hL (toRound W), lands h hL⟩⟩, fun ρ h hL u => ⟨fun _ => 0, by
  rw [Row.roundAt, Option.isSome_map, show Rime.le (fun _ : Fin 14 => 0) = 0 by simp [Rime.le]]
  exact round_zero W (sized h hL) (centre_lt h hL u)⟩⟩
end Ogive.Ints
