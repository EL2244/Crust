import Pingo.Ramp.Statement.Table
import Common.Tools.GaussBand
/-! The columns of the table. -/
noncomputable section
namespace Pingo.Ramp.Proof
open Finset Common Common.Gauss Coin

/-- `v₀` as a fraction. -/
def leastQ (K : Pingo.Ramp) (ρ : Row) : ℚ :=
  min (1 / K.piece.1 + (holders ρ).choose K.s / K.noise.1)⁻¹ (1 / K.piece.2 + (holders ρ).choose K.s / K.noise.2)⁻¹
theorem least_cast (K : Pingo.Ramp) (ρ : Row) : K.least ρ = leastQ K ρ := by simp [least, leastQ, onRow]
/-- The square root of `x` rounds to `n`. -/
def Near (x : ℚ) (n : ℕ) : Prop := 0 < n ∧ (n - 1 / 2) ^ 2 ≤ x ∧ x < (n + 1 / 2) ^ 2
instance (x n) : Decidable (Near x n) := by unfold Near; infer_instance
theorem Near.round {x : ℚ} {n : ℕ} (h : Near x n) : round √(x : ℝ) = n := by
  have h1 := (Rat.cast_le (K := ℝ)).2 h.2.1; have h2 := (Rat.cast_lt (K := ℝ)).2 h.2.2
  push_cast at h1 h2
  have := Real.le_sqrt_of_sq_le h1
  have := (Real.sqrt_lt' (by positivity)).2 h2
  rw [round_eq, Int.floor_eq_iff]; push_cast; constructor <;> linarith
theorem checks : ∀ z ∈ rows.zip printed, let ρ := z.1; let x := z.2; let K := rampOf ρ
    let all : ℚ := ρ.N.choose (ρ.active - 1)
    let rest (v w : ℕ) (h : ℚ) := (K.onPieces ρ * v + K.onNoises ρ * w) / h
    K.piece = steps x.v ∧ K.noise = steps x.w ∧
    (ρ.N - ρ.f).choose (holders ρ) = x.hidden ∧ (ρ.N - ρ.f).choose K.s = x.groups ∧ x.hidden + x.groups ≤ 24990 ∧
    Near (leastQ K ρ) x.least ∧
    |max (rest K.piece.1 K.noise.1 hard.1) (rest K.piece.2 K.noise.2 hard.2) - x.rest| < 0.00005 ∧
    Near (all * K.piece.1 / 2 ^ 20) x.whole.1 ∧ Near (all * K.piece.2 / 2 ^ 20) x.whole.2 ∧
    49 * (all * K.piece.1 / 2 ^ 20) < 0.0003 * ρ.dev1 ^ 2 ∧ 49 * (all * K.piece.2 / 2 ^ 20) < 0.0003 * ρ.dev2 ^ 2 ∧ 18 ≤ leastQ K ρ := by
  simp only [onPieces, onNoises, kept, weight, leastQ, Nat.choose_eq_fast_choose]
  decide +kernel
theorem emb_mem {n : ℕ} {δ : ℝ} (hn : n ≤ 24990) (h0 : 0 ≤ δ) (h : δ ≤ 2⁻¹ ^ 255) :
    2816 * (3 * n * δ + 2 ^ (-112.8 : ℝ)) ∈ Set.Ioo ((2 : ℝ) ^ (-101.35 : ℝ)) (2 ^ (-101.3 : ℝ)) := by
  have x0 : (2⁻¹ : ℝ) ^ 113 ≤ 2 ^ (-112.8 : ℝ) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have lo : (2 : ℝ) ^ (11.45 : ℝ) < 2816 := lt_of_pow_lt_pow_left₀ 20 (by norm_num) (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num)
  have hi : 2896 < (2 : ℝ) ^ (11.5 : ℝ) := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul two_pos.le]; norm_num)
  have m : n * δ ≤ 24990 * 2⁻¹ ^ 255 := mul_le_mul (by exact_mod_cast hn) h h0 (by norm_num)
  have m0 : 0 ≤ n * δ := by positivity
  have p : (0 : ℝ) < 2 ^ (-112.8 : ℝ) := by positivity
  rw [show (-101.35 : ℝ) = 11.45 + -112.8 by norm_num, show (-101.3 : ℝ) = 11.5 + -112.8 by norm_num, Real.rpow_add two_pos,
    Real.rpow_add two_pos, mul_assoc]
  have a := mul_lt_mul_of_pos_right lo p; have b := mul_lt_mul_of_pos_right hi p
  generalize (2 : ℝ) ^ (-112.8 : ℝ) = x at *
  norm_num at x0 m
  exact ⟨by linarith, by linarith⟩
theorem one_rounding : (1 + delta 2) / (1 - delta 3) ≤ Real.exp (2 ^ (-112.8 : ℝ)) := by
  have up : 1.07 ≤ (2 : ℝ) ^ (0.1 : ℝ) := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul two_pos.le]; norm_num)
  have x0 : (2⁻¹ : ℝ) ^ 113 ≤ 2 ^ (-112.9 : ℝ) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have x1 : (2 : ℝ) ^ (-112.9 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
  have d3 : delta 3 ≤ 2⁻¹ ^ 255 := delta_three_le.trans (by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
  have d2 := delta_two_le; have d0 := delta_nonneg 3
  have b := mul_le_mul_of_nonneg_right up (x0.trans' (by positivity))
  rw [← Real.rpow_add two_pos, show (0.1 + -112.9 : ℝ) = -112.8 by norm_num] at b
  refine le_trans ?_ ((add_le_add_left b 1).trans (Real.add_one_le_exp _))
  rw [div_le_iff₀ (Gauss.one_sub_delta_pos (by norm_num))]
  have := mul_le_mul_of_nonneg_right x1 d0
  norm_num at x0 d3
  nlinarith
theorem columns : Columns := by
  refine ⟨rfl, one_rounding, fun z hz => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := checks z hz
  have d : delta √((rampOf z.1).least z.1 / 2) ≤ 2⁻¹ ^ 255 := by
    have := (Rat.cast_le (K := ℝ)).2 h12
    refine (delta_antitone (by norm_num) (Real.le_sqrt_of_sq_le (by rw [least_cast]; push_cast at this; linarith))).trans
      (delta_three_le.trans ?_)
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  refine ⟨h1, h2, h3, h4, h5, by rw [least_cast]; exact h6.round, h7, by exact_mod_cast h8.round, by exact_mod_cast h9.round, h10, h11,
    d.trans (by norm_num), emb_mem (by omega) (delta_nonneg _) d⟩
end Pingo.Ramp.Proof
