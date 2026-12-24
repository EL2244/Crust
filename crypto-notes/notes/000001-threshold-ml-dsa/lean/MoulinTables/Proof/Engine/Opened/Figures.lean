import MoulinTables.Statement.Engine.Opened
import SeedEngine.Keyed.Proof.Streams

/-! # The terms beside those of the set-up, in numbers -/
noncomputable section
set_option exponentiation.threshold 600
namespace MoulinTables.Opened
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified

theorem perStep_le (G : Setting) [G.Chosen] (hH : Fintype.card G.H ≤ 25) (hf : #G.family ≤ 2 ^ 16) : G.perStep ≤ 2 ^ 21 := by
  have c := Keyed.Proof.termCount G {G.plus}
  have a : (Fintype.card G.H - #G.corrupt).choose 2 ≤ Nat.choose 25 2 := Nat.choose_le_choose 2 (by omega)
  have b : #{B ∈ G.family | Disjoint B G.corrupt} ≤ 2 ^ 16 := (card_filter_le ..).trans hf
  have d : G.perStep ≤ #(hiddenKeys {G.plus}) * 26 := sum_le_card_nsmul _ _ 26 fun k _ => by
    rcases k with _ | _ | _ <;> simp only [perKey] <;> omega
  rw [card_singleton] at c
  norm_num [Nat.choose] at a
  omega

theorem figures : Figures := by
  intro G _ Y S X z b N p m n hH hS deep width rowed res dg fresh key mac fam k link apart most first hb δ η hp hn steps salts tests hm
  have step : (G.perStep : ℝ) ≤ 2 ^ 21 := by exact_mod_cast perStep_le G hH fam
  have per : X.perCall ≤ 14 * (3 / 2 ^ 256) := by
    refine mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ (1 / 2 ^ 256) fun c hc => ?_).trans ?_) (by norm_num)
    · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast res c hc)
    · rw [nsmul_eq_mul, mul_one_div]; gcongr; exact_mod_cast rowed
  have per0 : 0 ≤ X.perCall := by unfold Profile.perCall; positivity
  let c : ℕ := N.hashes + p + N.steps + 2 * N.steps
  have hc : c ≤ 2 ^ 128 + 2 ^ 102 := by omega
  have calls : Counts.calls { N with hashes := N.hashes + p + N.steps } G = c := by simp [Counts.calls, deep, parts, c]
  have all : Counts.all { N with hashes := N.hashes + p + N.steps } X ≤ 2 ^ 134 := by
    have := Nat.mul_le_mul (show 1 + X.width ≤ 28 by omega) hc
    simp only [Counts.all, calls]; omega
  have keys : (1 + Y.first.keys + 3 * z.most * Fintype.card G.Sets) * (N.hashes + p + N.steps + N.steps + m) ≤ 2 ^ 27 * 2 ^ 129 := by
    have := Nat.mul_le_mul (show 3 * z.most ≤ 12 by omega) hS
    exact Nat.mul_le_mul (by omega) (by omega)
  have lays : n + m + Fintype.card G.Sets * N.steps ≤ 2 ^ 128 + 2 ^ 124 := by
    have := Nat.mul_le_mul hS steps; omega
  have units : (1 + b) * (N.hashes + p + 2 * N.steps + m) + N.salts + n + (z.most + b) * (n + m + Fintype.card G.Sets * N.steps) ≤ 2 ^ 164 := by
    have := Nat.mul_le_mul (show 1 + b ≤ 2 ^ 33 by omega) (show N.hashes + p + 2 * N.steps + m ≤ 2 ^ 129 by omega)
    have := Nat.mul_le_mul (show z.most + b ≤ 2 ^ 33 by omega) lays
    omega
  have salt : N.salts * (p + N.salts) ≤ 2 ^ 100 * 2 ^ 129 := Nat.mul_le_mul salts (by omega)
  have c' : (c : ℝ) ≤ 2 ^ 128 + 2 ^ 102 := by exact_mod_cast hc
  have t1 : 3 * ((Counts.all { N with hashes := N.hashes + p + N.steps } X : ℕ) : ℝ) ^ 2 / 2 ^ 512 ≤ 3 * (2 ^ 134) ^ 2 / 2 ^ 512 := by gcongr; exact_mod_cast all
  have t2 : (N.tests : ℝ) * (1 / 2 ^ 256 + 1 / 2 ^ 256) ≤ 2 ^ 100 * (1 / 2 ^ 256 + 1 / 2 ^ 256) := by gcongr; exact_mod_cast tests
  have t3 : (c : ℝ) * X.perCall ≤ (2 ^ 128 + 2 ^ 102) * (14 * (3 / 2 ^ 256)) := by gcongr
  have t4 : (G.perStep : ℝ) * m * z.δ ≤ 2 ^ 21 * 2 ^ 100 * (1 / 2 ^ 247) :=
    (mul_le_mul_of_nonneg_left δ (by positivity)).trans (by gcongr; exact_mod_cast hm)
  have t5 : (z.apart : ℝ) * (c : ℝ) ^ 2 / 2 ^ 512 ≤ 1 * (2 ^ 128 + 2 ^ 102) ^ 2 / 2 ^ 512 := by gcongr; exact_mod_cast apart
  have t6 : 2 * (c : ℝ) * z.η ≤ 2 * (2 ^ 128 + 2 ^ 102) * (1 / 2 ^ 260) := (mul_le_mul_of_nonneg_left η (by positivity)).trans (by gcongr)
  have t7 : (N.salts : ℝ) * (p + N.salts) / 2 ^ 512 ≤ 2 ^ 100 * 2 ^ 129 / 2 ^ 512 := by gcongr ?_ / _; exact_mod_cast salt
  have t8 : 6 * ((1 + Y.first.keys + 3 * z.most * Fintype.card G.Sets) * (((N.hashes + p + N.steps : ℕ) : ℝ) + N.steps + m)) ^ 2 / 2 ^ 512 ≤
      6 * (2 ^ 27 * 2 ^ 129) ^ 2 / 2 ^ 512 := by gcongr 6 * ?_ ^ 2 / _; exact_mod_cast keys
  have t9 : (n : ℝ) / 2 ^ 256 ≤ 2 ^ 128 / 2 ^ 256 := by gcongr; exact_mod_cast hn
  have t10 : (((1 + b) * (N.hashes + p + 2 * N.steps + m) + N.salts + n + (z.most + b) * (n + m + Fintype.card G.Sets * N.steps) : ℕ) : ℝ) ^ 2 / 2 ^ 512 ≤
      (2 ^ 164) ^ 2 / 2 ^ 512 := by gcongr; exact_mod_cast units
  have t11 : ((n + m + Fintype.card G.Sets * N.steps : ℕ) : ℝ) * z.δ ≤ (2 ^ 128 + 2 ^ 124) * (1 / 2 ^ 247) :=
    (mul_le_mul_of_nonneg_left δ (by positivity)).trans (by gcongr; exact_mod_cast lays)
  simp only [price, bound, readCost, cost, calls, dg, fresh, key, mac, k, link, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero]
  refine lt_of_le_of_lt (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) (add_le_add t4 t5)) t6) t7) t8) t9)
    (add_le_add t10 t11)) ?_
  norm_num

end MoulinTables.Opened
