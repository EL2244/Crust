import Ml87.Glaze.Groups.Proof.Check.Rows
import Ml87.Glaze.Centred.Proof.Check.Meet
-- A copy of `Ml87.Glaze.Joined.Proof.Check.Meet` for keys on small groups.
/-! # Conditions on the rows -/
noncomputable section
namespace Glaze.Game.Joined.Check
open Common hiding Vec
open Common.KeyOnly JointTest Classical Real
open Finset hiding image
open Centred (exp_step window_near)

theorem blocks {L : Line} (h : L ∈ lines) (low : L.number < 150) : L.K = round (exp (L.level / 1000) / (1 - exp (-3.5))) := by
  have n : ∀ L ∈ lines, L.number < 150 → 2 * L.K * 9698027 * (10 ^ 12) ^ L.level ≤ 2 * 10 ^ 7 * 1001000500166 ^ L.level + 9698027 * (10 ^ 12) ^ L.level ∧ 1 ≤ L.K ∧
      2 * 10 ^ 7 * 1001000500167 ^ L.level < (2 * L.K + 1) * 9698026 * (10 ^ 12) ^ L.level := by decide +kernel
  obtain ⟨n1, k, n2⟩ := n L h low
  obtain ⟨a, b⟩ := exp_step L.level
  obtain ⟨w1, w2⟩ := window_near
  have n1 : (2 * L.K * 9698027 * (10 ^ 12) ^ L.level : ℝ) ≤ 2 * 10 ^ 7 * 1001000500166 ^ L.level + 9698027 * (10 ^ 12) ^ L.level := by exact_mod_cast n1
  have n2 : (2 * 10 ^ 7 * 1001000500167 ^ L.level : ℝ) < (2 * L.K + 1) * 9698026 * (10 ^ 12) ^ L.level := by exact_mod_cast n2
  have k : (1 : ℝ) ≤ L.K := by exact_mod_cast k
  rw [div_pow, div_le_iff₀ (by positivity)] at a
  rw [div_pow, le_div_iff₀ (by positivity)] at b
  have p : (0 : ℝ) < (10 ^ 12) ^ L.level := by positivity
  generalize ((10 : ℝ) ^ 12) ^ L.level = P at *
  generalize exp (L.level / 1000) = E at *
  have c : (2 * L.K - 1) * 9698027 ≤ 2 * 10 ^ 7 * E := le_of_mul_le_mul_left (by nlinarith) p
  have d : 2 * 10 ^ 7 * E < (2 * L.K + 1) * 9698026 := lt_of_mul_lt_mul_left (by nlinarith) p.le
  generalize 1 - exp (-3.5) = W at *
  symm
  rw [round_eq, Int.floor_eq_iff, ← sub_le_iff_le_add, ← lt_sub_iff_add_lt, le_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  push_cast
  constructor <;> nlinarith
theorem ranges : ∀ L ∈ lines, (0 < L.m₀ ∧ L.m₀ < 2 ^ 7 ∧ L.m₁ < 2 ^ 11 ∧ 0 < L.follow.b ∧ L.follow.b ≤ 45200 ∧ |L.follow.C| < 2 ^ 40 ∧ 0 < L.slack ∧ L.slack < 2 ^ 32 ∧
      0 < L.follow.N₁ ∧ L.follow.N₁ ≤ 1120700) ∧
    (L.T ≤ L.T' ∧ L.T' ≤ L.N ∧ L.T' ≤ 2 * L.T - 1) ∧ (L.D ≤ 2520 ∧ L.D.Coprime 1048573) ∧ (L.dev₀ ≠ 0 ∧ L.bits = 11 ∧ L.comb = 128) := by decide +kernel
theorem rowsMeet : RowsMeet := fun L h => by
  have n : ∀ L ∈ lines, 0 < L.T' ∧ let v (d : ℕ) : ℤ := 12 * d ^ 2 - L.T' * L.cell ^ 2; let d₀ := if L.dev₀ = 0 then L.dev₂ else L.dev₀
      0 ≤ v L.dev₂ ∧ v L.dev₂ ≤ v d₀ ∧ v d₀ ≤ 12 * L.dev₁ ^ 2 ∧ 100 * (12 * L.dev₁ ^ 2 - 3072 * L.T') ≤ 3844 * (v L.dev₂ - 3072 * L.T') := by decide +kernel
  obtain ⟨t, v0, v1, v2, v3⟩ := n L h
  obtain ⟨r1, r2, r3, r4⟩ := ranges L h
  have t : (0 : ℝ) < L.T' := by exact_mod_cast t
  simp only at v0 v1 v2 v3
  generalize hd : (if L.dev₀ = 0 then L.dev₂ else L.dev₀) = d₀ at v1 v2
  have v0 : (0 : ℝ) ≤ 12 * L.dev₂ ^ 2 - L.T' * L.cell ^ 2 := by exact_mod_cast v0
  have v1 : (12 * L.dev₂ ^ 2 - L.T' * L.cell ^ 2 : ℝ) ≤ 12 * d₀ ^ 2 - L.T' * L.cell ^ 2 := by exact_mod_cast v1
  have v2 : (12 * d₀ ^ 2 - L.T' * L.cell ^ 2 : ℝ) ≤ 12 * L.dev₁ ^ 2 := by exact_mod_cast v2
  have v3 : (100 * (12 * L.dev₁ ^ 2 - 3072 * L.T') : ℝ) ≤ 3844 * (12 * L.dev₂ ^ 2 - L.T' * L.cell ^ 2 - 3072 * L.T') := by exact_mod_cast v3
  have e1 : L.dev.1 ^ 2 = 12 * L.dev₁ ^ 2 / (12 * L.T') := by rw [Row.dev, sq_sqrt (by positivity)]; field_simp
  have e2 : L.dev.2 ^ 2 = (12 * L.dev₂ ^ 2 - L.T' * L.cell ^ 2) / (12 * L.T') := sq_sqrt (by positivity)
  have e0 : L.devZero ^ 2 = (12 * d₀ ^ 2 - L.T' * L.cell ^ 2) / (12 * L.T') := by
    rw [Row.devZero, hd]; exact sq_sqrt (div_nonneg (v0.trans v1) (by positivity))
  refine ⟨by rwa [C_eq h, N₁_eq h, b_eq h], r2, r3, r4, ⟨sqrt_le_sqrt ?_, sqrt_le_sqrt ?_, ?_⟩, blocks h⟩
  · rw [e2, e0]; gcongr
  · rw [e0, e1]; gcongr
  · show √(L.dev.1 ^ 2 - 16 ^ 2) ≤ 6.2 * √(L.dev.2 ^ 2 - 16 ^ 2)
    rw [← sqrt_sq (show (0 : ℝ) ≤ 6.2 by norm_num), ← sqrt_mul (by positivity), e1, e2]
    refine sqrt_le_sqrt ?_
    rw [div_sub' (by positivity), div_sub' (by positivity), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Glaze.Game.Joined.Check
