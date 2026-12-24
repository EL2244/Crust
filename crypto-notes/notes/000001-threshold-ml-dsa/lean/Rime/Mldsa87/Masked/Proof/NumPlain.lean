import Rime.Mldsa87.Masked.Proof.NumMean
import Rime.Mldsa87.Masked.Proof.NumSpec
open Rime.Mldsa87.MaskedForm.Constants
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Mldsa87.MaskedForm.Num
open Real Shared.Games Rime.Mldsa87.MaskedForm.Core
theorem pow_near {x δ z : ℝ} {n : ℕ} (h0 : 0 ≤ x) (h : x ≤ 1 + δ) (hz : n * δ ≤ z) (z0 : 0 ≤ z) (z1 : z ≤ 1) : x ^ n ≤ 1 + z + z ^ 2 := by
  have a := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := z) (by rwa [abs_of_nonneg z0]))).2
  refine (pow_le_pow_left₀ h0 (h.trans (by linarith [add_one_le_exp δ] : _ ≤ exp δ)) n).trans ?_
  rw [← exp_nat_mul]; linarith [exp_le_exp.2 hz]
theorem ec_close : ec ≤ 1 + 1.01 / 2 ^ 109 := by unfold ec; rw [eps_eq, div_le_iff₀ (by norm_num)]; norm_num
theorem ec_pow' {n : ℕ} (h : n ≤ 1920 * 2 ^ 64) : ec ^ n ≤ 1 + 1 / 2 ^ 34 := by
  have : (n : ℝ) ≤ 1920 * 2 ^ 64 := by exact_mod_cast h
  exact (pow_near (z := 0.95 / 2 ^ 34) (by linarith [one_le_ec]) ec_close
    ((mul_le_mul_of_nonneg_right this (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)).trans (by norm_num)
theorem ec_pow {n : ℕ} (h : n ≤ 500 * 2 ^ 64) : ec ^ n ≤ 1 + 1 / 2 ^ 35 := by
  have : (n : ℝ) ≤ 500 * 2 ^ 64 := by exact_mod_cast h
  exact (pow_near (z := 1 / 2 ^ 36) (by linarith [one_le_ec]) ec_close
    ((mul_le_mul_of_nonneg_right this (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)).trans (by norm_num)
theorem vector_le : 0 ≤ vector ∧ 2 ^ 64 * vector ≤ 1 / 94000 := by
  have a : (2 : ℝ) ^ (-0.43 : ℝ) ≤ 1000 / 1347 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show 100 ≠ 0 by norm_num), ← rpow_natCast, ← rpow_mul (by norm_num),
      show (-0.43 : ℝ) * (100 : ℕ) = -(43 : ℕ) by norm_num, rpow_neg (by norm_num), rpow_natCast]
    norm_num
  have b : (2 : ℝ) ^ (-92.43 : ℝ) = 1 / 2 ^ 92 * 2 ^ (-0.43 : ℝ) := by
    rw [show (-92.43 : ℝ) = -(92 : ℕ) + -0.43 by norm_num, rpow_add (by norm_num), rpow_neg (by norm_num), rpow_natCast, one_div]
  have c : (2 : ℝ) ^ (-118.1 : ℝ) ≤ 1 / 2 ^ 118 := by
    refine (rpow_le_rpow_of_exponent_le (by norm_num) (show (-118.1 : ℝ) ≤ -(118 : ℕ) by norm_num)).trans (le_of_eq ?_)
    rw [rpow_neg (by norm_num), rpow_natCast, one_div]
  unfold vector
  refine ⟨by positivity, ?_⟩
  rw [b]; norm_num at a c ⊢; linarith
variable {F : Frame} {φ : Figures}
theorem loop_le (ht : F.tries = 480) (he : φ.e = ec) (hp : φ.p0 = p0) :
    0 ≤ loopFactor F φ ∧ loopFactor F φ ≤ 1 + 0.9 / 2 ^ 91 := by
  have e1 := one_le_ec; have e2 := ec_close
  have r1 : 1 - p0 / (8 * ec) ≤ 0.87663 := by
    have : 0.12337 ≤ p0 / (8 * ec) := by unfold p0; rw [le_div_iff₀ (by linarith)]; norm_num at e2 ⊢; linarith
    linarith
  have r0 : 0 ≤ 1 - p0 / (8 * ec) := by
    have : p0 / (8 * ec) ≤ 1 := by unfold p0; rw [div_le_one (by linarith)]; linarith
    linarith
  have s : (1 - p0 / (8 * ec)) ^ 480 ≤ 0.89 / 2 ^ 91 := (pow_le_pow_left₀ r0 r1 480).trans (by norm_num)
  have q := pow_le_pow_left₀ (by linarith) e2 2
  unfold loopFactor; rw [ht, he, hp]
  generalize (1 - p0 / (8 * ec)) ^ 480 = w at s
  have w1 : 0 < 1 - w := by norm_num at s; linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ w1]; norm_num at s q ⊢; linarith
theorem near1 {m : ℕ} (ht : F.tries = 480) (he : φ.e = ec) (hp : φ.p0 = p0) (hn : F.na ≤ 240 * 2 ^ 64) (hm : m * F.na ≤ 1920 * 2 ^ 64) :
    Near1 F φ m := by
  have l := loop_le ht he hp
  have : (F.na : ℝ) ≤ 240 * 2 ^ 64 := by exact_mod_cast hn
  refine ⟨(pow_near (z := 216 / 2 ^ 27) l.1 l.2 ((mul_le_mul_of_nonneg_right this (by norm_num)).trans (by norm_num)) (by norm_num)
    (by norm_num)).trans (by norm_num), he ▸ ec_pow (by omega), he ▸ ec_pow' hm⟩
theorem flip_le {u : ℝ} {f : ℕ} (h0 : 0 < u) (hf : 1000 < f) (h : u ≤ 1 - 1000 / f) : 0 ≤ u⁻¹ / (u⁻¹ - 1) ∧ u⁻¹ / (u⁻¹ - 1) ≤ f / 1000 := by
  have f0 : (1000 : ℝ) < f := by exact_mod_cast hf
  have k : (0 : ℝ) < 1000 / f := by positivity
  have e : u⁻¹ / (u⁻¹ - 1) = 1 / (1 - u) := by have : 1 - u ≠ 0 := by linarith
                                               field_simp
  rw [e]
  exact ⟨div_nonneg zero_le_one (by linarith), (one_div_le_one_div_of_le k (by linarith)).trans (le_of_eq (by field_simp))⟩
theorem unset_nonneg (v B) : 0 ≤ unsetBound F φ v B := by unfold unsetBound; positivity
theorem deltas : 0 ≤ deltaA ∧ 0 ≤ deltaE ∧ deltaA + deltaE ≤ 1 / 2 ^ 249 := by
  have a : deltaA = 1 / 2 ^ 290 := zneg 290
  have b : deltaE = 1 / 2 ^ 250 := zneg 250
  rw [a, b]; norm_num
theorem end_le {m f : ℕ} (N : Near1 F φ m) (l0 : 0 ≤ loopFactor F φ) (he : φ.e = ec) (hA : φ.dA = deltaA) (hE : φ.dE = deltaE)
    (hc : φ.cell = cell) (hn : F.na ≤ 240 * 2 ^ 64) (L : 0 ≤ F.least / (F.least - 1) ∧ F.least / (F.least - 1) ≤ f / 1000) (v B weak) :
    0 ≤ endBound F φ v B weak ∧ endBound F φ v B weak ≤
      ending f (mlweAt F.dist.exact ((Core.toKey F (.claim weak)).run B)) (unsetBound F φ v B) weak := by
  have d := deltas; have U := unset_nonneg (F := F) (φ := φ) v B
  have x : 0 ≤ mlweAt F.dist.exact ((Core.toKey F (.claim weak)).run B) := abs_nonneg _
  have n1 : (F.na : ℝ) ≤ 240 * 2 ^ 64 := by exact_mod_cast hn
  have c0 : 0 ≤ cell := by unfold cell; positivity
  have c1 : cell ≤ 1 / 2 ^ 590 := by
    rw [← zneg 590]; unfold cell; exact zpow_le_zpow_right₀ one_le_two (by omega)
  have t : 8 * (F.na : ℝ) ^ 2 * cell + 8 * F.na / 2 ^ 512 ≤ 1 / 2 ^ 437 := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) n1 2) (show (0 : ℝ) ≤ 8 by norm_num)) c1 c0 (by norm_num)
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left n1 (show (0 : ℝ) ≤ 8 by norm_num)) (show (0 : ℝ) ≤ 2 ^ 512 by positivity)
    norm_num at *; linarith
  have e0 : 0 ≤ φ.e := he ▸ by linarith [one_le_ec]
  have p0 := pow_nonneg l0 F.na
  unfold endBound ending; rw [hA, hE, hc]
  generalize mlweAt _ _ = x' at *
  generalize unsetBound F φ v B = U' at *
  cases weak
  · have y0 : 0 ≤ F.least / (F.least - 1) * (loopFactor F φ ^ F.na * U') + 8 * (F.na : ℝ) ^ 2 * cell + 8 * F.na / 2 ^ 512 := by
      exact add_nonneg (add_nonneg (mul_nonneg L.1 (mul_nonneg p0 U)) (mul_nonneg (by positivity) c0)) (by positivity)
    have y := add_le_add (mul_le_mul L.2 (mul_le_mul_of_nonneg_right N.1 U) (mul_nonneg p0 U) (by positivity)) t
    rw [← add_assoc] at y
    have z := mul_le_mul N.2.1 y y0 (by norm_num)
    have z0 := mul_nonneg (pow_nonneg e0 (2 * F.na)) y0
    simp only [Bool.false_eq_true, if_false]
    exact ⟨mul_nonneg p0 (by linarith [d.1, d.2.1]), mul_le_mul N.1 (by linarith [d.2.2]) (by linarith [d.1, d.2.1]) (by norm_num)⟩
  · simp only [if_true]
    exact ⟨mul_nonneg p0 (by linarith [d.1, d.2.1]), mul_le_mul N.1 (by linarith [d.2.2]) (by linarith [d.1, d.2.1]) (by norm_num)⟩
theorem rate_nonneg (G : Setting) : 0 ≤ passRate G := by unfold passRate; split_ifs <;> positivity
theorem plain_le {P s l X X' e x : ℝ} {k Λ a : ℕ} (hP : 0 ≤ P) (hs : s ≤ k / 94000) (hl : l ≤ Λ / 100) (ha : 1 ≤ a) (X0 : 0 ≤ X) (hX : X ≤ X')
    (x0 : 0 ≤ x) : 1 / P * (deltaA + deltaE + exp s * ((√(exp (l / a) * X ^ (1 - 1 / a : ℝ) + e) + x) ^ 2) ^ (1 - 1 / 16384 : ℝ)) ≤
    1 / P * (1 / 2 ^ 249 + exp (k / 94000) * ((√(exp (Λ / 100 / a) * X' ^ (1 - 1 / a : ℝ) + e) + x) ^ 2) ^ (1 - 1 / 16384 : ℝ)) := by
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have θ : (0 : ℝ) ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; exact a1
  refine mul_le_mul_of_nonneg_left (add_le_add deltas.2.2 (mul_le_mul (exp_le_exp.2 hs) (rpow_le_rpow (sq_nonneg _)
    (pow_le_pow_left₀ (by positivity) (add_le_add (sqrt_le_sqrt (add_le_add (mul_le_mul (exp_le_exp.2 (by gcongr))
      (rpow_le_rpow X0 hX θ) (rpow_nonneg X0 _) (exp_pos _).le) le_rfl)) le_rfl) 2) (by norm_num)) (rpow_nonneg (sq_nonneg _) _)
    (exp_pos _).le)) (by positivity)
end Rime.Mldsa87.MaskedForm.Num
