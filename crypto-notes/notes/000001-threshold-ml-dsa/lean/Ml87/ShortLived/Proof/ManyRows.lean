import Ml87.ShortLived.Statement.ManyRows
import Ml87.ShortLived.Proof.AtRows
import Ml87.Common.Ladder.Main
-- A copy of `ShortLived.Proof.ManyRows` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The factors of the bound for many signers, at the rows -/
set_option exponentiation.threshold 16000
noncomputable section
namespace ShortLived.Many
open Common ShortLived Real

theorem split_part {p s : ℝ} (hs : 2 < s) (hp : s < p) (h : 4 * p ^ 2 ≤ s ^ 2 * (p ^ 2 - s ^ 2)) :
    2 * p ≤ s * √(p ^ 2 - s ^ 2) := by
  have h0 : 0 ≤ p ^ 2 - s ^ 2 := by nlinarith
  refine (pow_le_pow_iff_left₀ (by linarith) (mul_nonneg (by linarith) (sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, sq_sqrt h0]; linarith
theorem splits_of {S : Signer} {W : Widths} (p1 : 6.5 ≤ Widths.post S.B W.s1 W.y1) (p2 : 4.2 ≤ Widths.post S.B W.s2 W.y2) :
    Splits S W sigma0 := by
  refine ⟨by norm_num [sigma0], by norm_num [sigma0], by simp only [sigma0]; linarith, by simp only [sigma0]; linarith,
    split_part (by norm_num [sigma0]) (by simp only [sigma0]; linarith) ?_,
    split_part (by norm_num [sigma0]) (by simp only [sigma0]; linarith) ?_⟩
  · simp only [sigma0]; nlinarith
  · simp only [sigma0]; nlinarith
theorem delta_small : Gauss.delta 2 ≤ 1 / 2 ^ 112 := by
  refine Gauss.delta_two_le.trans ?_
  rw [one_div, ← rpow_natCast, ← rpow_neg (by norm_num)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
theorem band : 1 ≤ (1 + Gauss.delta 2) / (1 - Gauss.delta 2) ∧
    (1 + Gauss.delta 2) / (1 - Gauss.delta 2) ≤ exp (3 / 2 ^ 112) := by
  have d0 := Gauss.delta_nonneg 2
  have d1 := delta_small
  have d2 : Gauss.delta 2 ≤ 1 / 4 := d1.trans (by norm_num)
  refine ⟨(one_le_div (by linarith)).2 (by linarith), ?_⟩
  have : (1 + Gauss.delta 2) / (1 - Gauss.delta 2) ≤ 1 + 3 * Gauss.delta 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have e := add_one_le_exp (3 / 2 ^ 112 : ℝ)
  have : 3 * Gauss.delta 2 ≤ 3 / 2 ^ 112 := by linarith
  linarith
theorem one_le_chi (S : Signer) : 1 ≤ chi S := one_le_exp (by positivity)
theorem one_le_pre (S : Signer) : 1 ≤ preFactor S (1 / 2 ^ 77) :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_chi S)) (one_le_pow₀ band.1)
theorem step_le (S : Signer) (hc : S.cap ≤ 3963) : stepFactor S (1 / 2 ^ 77) ≤ exp (3 / 5 / 2 ^ 64) := by
  have hc' : (S.cap : ℝ) ≤ 3963 := by exact_mod_cast hc
  have h0 : (0 : ℝ) ≤ S.cap := Nat.cast_nonneg _
  have hp : (1 + 1 / 2 ^ 77 : ℝ) ^ (S.cap + 1) ≤ exp ((S.cap + 1 : ℕ) * (1 / 2 ^ 77)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (1 / 2 ^ 77 : ℝ)]) _
  have hb : ((1 + Gauss.delta 2) / (1 - Gauss.delta 2)) ^ 3840 ≤ exp ((3840 : ℕ) * (3 / 2 ^ 112)) := by
    rw [exp_nat_mul]; exact pow_le_pow_left₀ (by linarith [band.1]) band.2 _
  have hb0 : 0 ≤ ((1 + Gauss.delta 2) / (1 - Gauss.delta 2)) ^ 3840 := pow_nonneg (by linarith [band.1]) _
  unfold stepFactor preFactor chi
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hp (exp_pos _).le) hb hb0 (by positivity))
    (exp_pos _).le).trans ?_
  simp only [← exp_add]
  apply exp_le_exp.2
  push_cast
  have a : (2 * (S.cap + 1) * 3840 / 2 ^ 100 : ℝ) ≤ 2 * 3964 * 3840 / 2 ^ 100 := by gcongr; linarith
  have b : ((S.cap + 1) * (1 / 2 ^ 77) : ℝ) ≤ 3964 * (1 / 2 ^ 77) := by gcongr; linarith
  have c : (3964 * (1 / 2 ^ 77) + 2 * 3964 * 3840 / 2 ^ 100 + 3840 * (3 / 2 ^ 112) + 2 * 3964 * 3840 / 2 ^ 100 : ℝ) ≤
      3 / 5 / 2 ^ 64 := by norm_num
  linarith
theorem pow_le (S : Signer) (hc : S.cap ≤ 3963) {k : ℕ} (hk : k ≤ 2 ^ 40 + 1) : stepFactor S (1 / 2 ^ 77) ^ k ≤ 1 + 1 / 2 ^ 23 := by
  have s0 : 0 ≤ stepFactor S (1 / 2 ^ 77) := mul_nonneg (by linarith [one_le_pre S]) (by linarith [one_le_chi S])
  have hk' : (k : ℝ) ≤ 2 ^ 40 + 1 := by exact_mod_cast hk
  refine (pow_le_pow_left₀ s0 (step_le S hc) k).trans ?_
  rw [← exp_nat_mul]
  have : (k : ℝ) * (3 / 5 / 2 ^ 64) ≤ 1 / 2 ^ 24 := (mul_le_mul_of_nonneg_right hk' (by positivity)).trans (by norm_num)
  exact (exp_le_exp.2 this).trans ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))

theorem factors_of (S : Signer) (c : S.cap ≤ 3963) {k : ℕ} (hk : k ≤ 2 ^ 40) :
    0 ≤ preFactor S (1 / 2 ^ 77) ∧ 1 ≤ stepFactor S (1 / 2 ^ 77) ∧ stepFactor S (1 / 2 ^ 77) ^ k ≤ 1 + 1 / 2 ^ 23 ∧
      stepFactor S (1 / 2 ^ 77) ^ k * preFactor S (1 / 2 ^ 77) ≤ 1 + 1 / 2 ^ 23 := by
  have p := one_le_pre S
  have x := one_le_chi S
  have s : 1 ≤ stepFactor S (1 / 2 ^ 77) := one_le_mul_of_one_le_of_one_le p x
  refine ⟨by linarith, s, pow_le S c (by omega), le_trans ?_ (pow_le S c (k := k + 1) (by omega))⟩
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) x) (pow_nonneg (by linarith) _)
theorem rowsSplit_all : RowsSplit := by
  intro w hw cap hc
  obtain ⟨-, p1, p2, -⟩ := Rows.rowsFit w hw cap
  exact ⟨splits_of p1 p2, fun k hk => factors_of _ (hc.trans (Rows.cap_le w hw)) hk⟩

/-- The right side of the bound, with its factors and small terms as numbers. -/
theorem side_le (S : Signer) (W : Widths) {U q m : ℕ} (𝒜 : Adversary S) (hc : S.cap ≤ 3963) (hU : U ≤ 2 ^ 40)
    (hN : calls S U q m ≤ 2 ^ 128) : side S W sigma0 (1 / 2 ^ 77) (16 / 2 ^ 1000) U q m 𝒜 ≤
    (1 + 1 / 2 ^ 23) * (∑ j ∈ Finset.range U, max 0 (mlweG sigma0 (toKeyG W sigma0 U j 𝒜)) +
      World.rom.stmsis87 (toSisMany W U 𝒜)) + 1 / 2 ^ 149 := by
  have fac : ∀ k ≤ 2 ^ 40, 0 ≤ preFactor S (1 / 2 ^ 77) ∧ 1 ≤ stepFactor S (1 / 2 ^ 77) ∧
      stepFactor S (1 / 2 ^ 77) ^ k ≤ 1 + 1 / 2 ^ 23 ∧ stepFactor S (1 / 2 ^ 77) ^ k * preFactor S (1 / 2 ^ 77) ≤ 1 + 1 / 2 ^ 23 :=
    fun k hk => factors_of S hc hk
  have c1 : (S.cap : ℝ) ≤ 3963 := by exact_mod_cast hc
  have c2 : (calls S U q m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hN
  have c3 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have pl : Ladder.World.plantLoss World.rom ≤ 1 / 2 ^ 190 := Ladder.Main.plantedSize.2.1
  have pl0 : 0 ≤ Ladder.World.plantLoss World.rom := ENNReal.toReal_nonneg
  have st : (S.cap : ℝ) * (2 * calls S U q m + 4 * S.cap + 4) * (16 / 2 ^ 1000) ≤ 1 / 2 ^ 800 := by
    calc _ ≤ (3963 : ℝ) * (2 * 2 ^ 128 + 4 * 3963 + 4) * (16 / 2 ^ 1000) := by gcongr
      _ ≤ _ := by norm_num
  have term : ∀ j ∈ Finset.range U, stepFactor S (1 / 2 ^ 77) ^ (U - 1 - j) *
      (S.cap * (2 * calls S U q m + 4 * S.cap + 4) * (16 / 2 ^ 1000) +
        preFactor S (1 / 2 ^ 77) * mlweG sigma0 (toKeyG W sigma0 U j 𝒜)) ≤
      2 / 2 ^ 800 + (1 + 1 / 2 ^ 23) * max 0 (mlweG sigma0 (toKeyG W sigma0 U j 𝒜)) := fun j _ => by
    obtain ⟨f0, f1, f2, f3⟩ := fac (U - 1 - j) (by omega)
    have z : 0 ≤ stepFactor S (1 / 2 ^ 77) ^ (U - 1 - j) := pow_nonneg (by linarith) _
    have a := mul_le_mul f2 st (by positivity) (by positivity)
    have b := mul_le_mul_of_nonneg_left (le_max_right 0 (mlweG sigma0 (toKeyG W sigma0 U j 𝒜))) (mul_nonneg z f0)
    have c := mul_le_mul_of_nonneg_right f3 (le_max_left 0 (mlweG sigma0 (toKeyG W sigma0 U j 𝒜)))
    have d : ((1 + 1 / 2 ^ 23) * (1 / 2 ^ 800) : ℝ) ≤ 2 / 2 ^ 800 := by norm_num
    rw [mul_add, ← mul_assoc (stepFactor S (1 / 2 ^ 77) ^ (U - 1 - j)) (preFactor S (1 / 2 ^ 77))]
    linarith
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at sum
  obtain ⟨-, f1, f2, -⟩ := fac U hU
  have s0 := Rows.stmsis_nonneg (toSisMany W U 𝒜)
  have small : (U : ℝ) * Ladder.World.plantLoss World.rom + U ^ 2 / 2 ^ 15357 + (calls S U q m : ℝ) ^ 2 / 2 ^ 512 ≤
      1 / 2 ^ 150 + 1 / 2 ^ 200 := by
    have a : (U : ℝ) * Ladder.World.plantLoss World.rom ≤ 2 ^ 40 * (1 / 2 ^ 190) := by gcongr
    have b : (U : ℝ) ^ 2 / 2 ^ 15357 ≤ (2 ^ 40) ^ 2 / 2 ^ 15357 := by gcongr
    have c : (calls S U q m : ℝ) ^ 2 / 2 ^ 512 ≤ (2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
    have d : ((2 ^ 40) ^ 2 / 2 ^ 15357 : ℝ) ≤ 1 / 2 ^ 300 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have e : (2 ^ 40 * (1 / 2 ^ 190) + 1 / 2 ^ 300 + (2 ^ 128) ^ 2 / 2 ^ 512 : ℝ) ≤ 1 / 2 ^ 150 + 1 / 2 ^ 200 := by norm_num
    linarith
  have last := mul_le_mul f2 (add_le_add_left small (World.rom.stmsis87 (toSisMany W U 𝒜))) (by positivity) (by positivity)
  have u : (U : ℝ) * (2 / 2 ^ 800) ≤ 2 ^ 40 * (2 / 2 ^ 800) := by gcongr
  have e : (2 ^ 40 * (2 / 2 ^ 800) + (1 + 1 / 2 ^ 23) * (1 / 2 ^ 150 + 1 / 2 ^ 200) : ℝ) ≤ 1 / 2 ^ 149 := by norm_num
  unfold side
  rw [show World.rom.stmsis87 (toSisMany W U 𝒜) + U * Ladder.World.plantLoss World.rom + U ^ 2 / 2 ^ 15357 +
    (calls S U q m : ℝ) ^ 2 / 2 ^ 512 = U * Ladder.World.plantLoss World.rom + U ^ 2 / 2 ^ 15357 +
    (calls S U q m : ℝ) ^ 2 / 2 ^ 512 + World.rom.stmsis87 (toSisMany W U 𝒜) by ring]
  linarith

theorem atRows_of (hB : Bound) : AtRows := by
  intro w hw cap hc U hU 𝒜 q m hN calls' out
  exact (hB _ _ _ _ _ U (Rows.rowsFit w hw cap).1 (rowsSplit_all w hw cap hc).1 𝒜 q m calls' out).trans
    (side_le _ _ 𝒜 (hc.trans (Rows.cap_le w hw)) hU hN)

/-- The shape of both right sides, with numbers. -/
theorem shape_le (S : Signer) (hc : S.cap ≤ 3963) {U : ℕ} (hU : U ≤ 2 ^ 40) (x : ℕ → ℝ) {y set e hash f : ℝ} (y0 : 0 ≤ y)
    (h1 : set ≤ e) (e0 : 0 ≤ e) (h2 : hash ≤ f) (f0 : 0 ≤ f) :
    ∑ j ∈ Finset.range U, stepFactor S (1 / 2 ^ 77) ^ (U - 1 - j) * (set + preFactor S (1 / 2 ^ 77) * x j) +
      stepFactor S (1 / 2 ^ 77) ^ U * (y + U * Ladder.World.plantLoss World.rom + U ^ 2 / 2 ^ 15357 + hash) ≤
    (1 + 1 / 2 ^ 23) * (∑ j ∈ Finset.range U, max 0 (x j) + y) + 2 ^ 41 * e + (1 + 1 / 2 ^ 23) * (1 / 2 ^ 150 + 1 / 2 ^ 300 + f) := by
  have c3 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have pl : Ladder.World.plantLoss World.rom ≤ 1 / 2 ^ 190 := Ladder.Main.plantedSize.2.1
  have pl0 : 0 ≤ Ladder.World.plantLoss World.rom := ENNReal.toReal_nonneg
  generalize hS : stepFactor S (1 / 2 ^ 77) = s
  generalize hP : preFactor S (1 / 2 ^ 77) = p
  have fac : ∀ k ≤ 2 ^ 40, 0 ≤ p ∧ 1 ≤ s ∧ s ^ k ≤ 1 + 1 / 2 ^ 23 ∧ s ^ k * p ≤ 1 + 1 / 2 ^ 23 := fun k hk =>
    hS ▸ hP ▸ factors_of _ hc hk
  have one : ∀ j ∈ Finset.range U, s ^ (U - 1 - j) * (set + p * x j) ≤ 2 * e + (1 + 1 / 2 ^ 23) * max 0 (x j) := fun j _ => by
    obtain ⟨g0, f1, f2, f3⟩ := fac (U - 1 - j) (by omega)
    have z : 0 ≤ s ^ (U - 1 - j) := pow_nonneg (by linarith) _
    have a := mul_le_mul_of_nonneg_left h1 z
    have a' := mul_le_mul_of_nonneg_right f2 e0
    have b := mul_le_mul_of_nonneg_left (le_max_right 0 (x j)) (mul_nonneg z g0)
    have c := mul_le_mul_of_nonneg_right f3 (le_max_left 0 (x j))
    rw [mul_add, ← mul_assoc]
    linarith
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at sum
  have small : (U : ℝ) * Ladder.World.plantLoss World.rom + U ^ 2 / 2 ^ 15357 ≤ 1 / 2 ^ 150 + 1 / 2 ^ 300 := by
    have a : (U : ℝ) * Ladder.World.plantLoss World.rom ≤ 2 ^ 40 * (1 / 2 ^ 190) := by gcongr
    have b : (U : ℝ) ^ 2 / 2 ^ 15357 ≤ (2 ^ 40) ^ 2 / 2 ^ 15357 := by gcongr
    have d : ((2 ^ 40) ^ 2 / 2 ^ 15357 : ℝ) ≤ 1 / 2 ^ 300 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have e : (2 ^ 40 * (1 / 2 ^ 190) : ℝ) = 1 / 2 ^ 150 := by norm_num
    linarith
  obtain ⟨-, f1, f2, -⟩ := fac U hU
  have last := (mul_le_mul_of_nonneg_left (show y + U * Ladder.World.plantLoss World.rom + U ^ 2 / 2 ^ 15357 + hash ≤
    y + (1 / 2 ^ 150 + 1 / 2 ^ 300 + f) by linarith) (pow_nonneg (by linarith : (0 : ℝ) ≤ s) U)).trans
    (mul_le_mul_of_nonneg_right f2 (by positivity))
  have u := mul_le_mul_of_nonneg_right c3 (show 0 ≤ 2 * e by linarith)
  linarith

theorem gains_one {q d h X C N : ℕ} (hC : h + X ≤ C) (hN : q + C ≤ N) (hd : d ≤ q) {U : ℕ} (hU : U ≤ N) (n1 : 1 ≤ N) :
    (Rules.quantum q d h).collide 1 X (1 / 2 ^ 512) + max 0 ((Rules.quantum q d h).search 1 X (U / 2 ^ 512)) ≤
      25 * ((d + C) * N ^ 2) / 2 ^ 512 := by
  have c1 : (h + X : ℝ) ≤ C := by exact_mod_cast hC
  have c2 : (q + C : ℝ) ≤ N := by exact_mod_cast hN
  have c3 : (d : ℝ) ≤ q := by exact_mod_cast hd
  have c4 : (1 : ℝ) ≤ N := by exact_mod_cast n1
  have c5 : (U : ℝ) ≤ N := by exact_mod_cast hU
  have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  simp only [Rules.quantum, Gains.quantum]
  rw [show max (2 * ((1 : ℕ) : ℝ) - 1) 0 = 1 by norm_num, Nat.cast_one]
  set r := √((d + C) * N : ℝ)
  have r0 : 0 ≤ r := sqrt_nonneg _
  have r2 : r ^ 2 = (d + C) * N := sq_sqrt (by positivity)
  have a : √(2 * (1 * d + 1 * h) * (1 * q + 1 * h)) ≤ 1.415 * r := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ (2 * (d + C) * N : ℝ) := by gcongr <;> linarith
      _ ≤ _ := by rw [mul_pow, r2]; nlinarith [show (0 : ℝ) ≤ (d + C) * N by positivity]
  have b : (X : ℝ) ≤ r := by
    refine le_sqrt_of_sq_le ?_
    rw [sq]; gcongr <;> linarith
  have D0 : (0 : ℝ) ≤ (d + C) * N ^ 2 := by positivity
  have col : ((2 * √(2 * (1 * d + 1 * h) * (1 * q + 1 * h)) + X) ^ 2 * ((1 * q + 1 * h + X) * (1 / 2 ^ 512)) : ℝ) ≤
      15 * ((d + C) * N ^ 2) / 2 ^ 512 :=
    calc _ ≤ ((2 * (1.415 * r) + r) ^ 2 * (N * (1 / 2 ^ 512)) : ℝ) := by gcongr; linarith
      _ = 14.6689 * (r ^ 2 * N) / 2 ^ 512 := by ring
      _ = 14.6689 * ((d + C) * N ^ 2) / 2 ^ 512 := by rw [r2]; ring
      _ ≤ _ := by gcongr; norm_num
  generalize hμ : (U / 2 ^ 512 : ℝ) = μ
  have h0 : 0 ≤ μ := hμ ▸ by positivity
  have hμ' : μ ≤ N / 2 ^ 512 := hμ ▸ by gcongr
  have a2 : √((X + 1 * h) * μ) ^ 2 = (X + 1 * h) * μ := sq_sqrt (by positivity)
  have b2 : √(1 * d * q * μ) ^ 2 = 1 * d * q * μ := sq_sqrt (by positivity)
  have a3 : ((X + 1 * h) * μ : ℝ) ≤ (d + C) * N * μ := by
    have : (X + 1 * h : ℝ) ≤ (d + C) * N := by nlinarith
    gcongr
  have b3 : (1 * d * q * μ : ℝ) ≤ (d + C) * N * μ := by gcongr <;> linarith
  have c6 : ((d + C) * N * μ : ℝ) ≤ (d + C) * N * (N / 2 ^ 512) := by gcongr
  have e : ((d + C) * N * (N / 2 ^ 512) : ℝ) = (d + C) * N ^ 2 / 2 ^ 512 := by ring
  have se : (√((X + 1 * h) * μ) + 2 * √(1 * d * q * μ)) ^ 2 ≤ 10 * ((d + C) * N ^ 2) / 2 ^ 512 := by
    have : (√((X + 1 * h) * μ) + 2 * √(1 * d * q * μ)) ^ 2 ≤ 2 * √((X + 1 * h) * μ) ^ 2 + 8 * √(1 * d * q * μ) ^ 2 := by
      nlinarith [sq_nonneg (√((X + 1 * h) * μ) - 2 * √(1 * d * q * μ))]
    rw [mul_div_assoc]; linarith
  exact (add_le_add col (max_le (by positivity) se)).trans (le_of_eq (by ring))

theorem atRowsQuantum_of (hB : BoundRules) (hM : Hop.RulesMeet) : AtRowsQuantum := by
  intro w hw cap hc U hU 𝒜 q d h m C N hC hN hd hN' caps out
  have b := hB (w.signer cap) _ _ _ _ U (Rows.rowsFit w hw cap).1 (rowsSplit_all w hw cap hc).1 𝒜.shadow m _ out
    ((hM _ _ _ _ _).2 𝒜 q d h caps)
  have k0 : (w.signer cap).cap ≤ 3963 := hc.trans (Rows.cap_le w hw)
  generalize hk : (w.signer cap).cap = k at k0
  have uc : U * k ≤ U * 3963 := Nat.mul_le_mul_left _ k0
  have c1 : (k : ℝ) ≤ 3963 := by exact_mod_cast k0
  have c3 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have hX : h + (5 * U * k + 2) ≤ C := by rw [Nat.mul_assoc]; omega
  have g8 : (k * (U * k) * (16 / 2 ^ 1000) : ℝ) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (3963 * (2 ^ 40 * 3963) * (16 / 2 ^ 1000) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have g6 : (Rules.quantum q d h).set 1 (5 * U * k + 4 * k + 8 * m + 8) k (k * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := by
    have : 1 * q + (5 * U * k + 4 * k + 8 * m + 8 + 1 * h) ≤ 2 ^ 256 := by rw [Nat.mul_assoc]; omega
    refine Rows.set_le (d := d) (s := 2 ^ 256) (by exact_mod_cast this) (by positivity) (by positivity) ?_ (by norm_num)
    calc _ ≤ (2 : ℝ) ^ 256 * (3963 * (16 / 2 ^ 1000)) := by gcongr
      _ ≤ _ := by norm_num
  have s := shape_le (w.signer cap) (hk ▸ k0) hU (fun j => mlweG sigma0 (toKeyG (S := w.signer cap) w.widths sigma0 U j 𝒜.shadow))
    (Rows.stmsis_nonneg (toSisMany (S := w.signer cap) w.widths U 𝒜.shadow)) (add_le_add g8 g6) (by positivity)
    (gains_one (U := U) hX hN hd (by omega) (by omega)) (by positivity)
  simp only [sideRules, hk, add_assoc] at b s
  have D0 : (0 : ℝ) ≤ (d + C) * N ^ 2 := by positivity
  linarith
end ShortLived.Many
