import Glaze.Finer.Game.Proof.Signing.SplitLocal
-- A copy of `Glaze.Game.Proof.Signing.Split` for cells of 11 bits and more signers.
/-! # From a coset to independent coefficients -/
noncomputable section
namespace Glaze.Game.Signing.Apart
open Common hiding Vec
open Common.Gauss JointTest Classical Real Prem
open Finset hiding image pi
open scoped ENNReal

/-- The second part as a wide Gaussian centre plus noise of width 240. -/
theorem blend {σ : ℝ × ℝ} {s : ℝ} (hs : 19298 ≤ s) (h0 : 0 < σ.2) (h1 : σ.2 ≤ 23500) (h2 : σ.2 ^ 2 = s ^ 2 + 240 ^ 2) (u : RealPair) (g : Pair → ℝ≥0∞) :
    Within (1 + .ofReal 0.00001) (mean (around σ u) g)
      (mean (each _ fun i => gauss s (u.2 i)) fun m => mean (around (σ.1, 240) (u.1, fun i => m i)) g) := by
  have h (i) := conv_gauss (a := s) (b := 240) (α := 3) (by linarith) (by norm_num) h0 h2 (by norm_num) (by linarith) (u.2 i) 0
  simp only [add_zero] at h
  have e : mean (each _ fun i => gauss s (u.2 i)) (fun m => mean (around (σ.1, 240) (u.1, fun i => m i)) g) =
      mean (indep₂ (fun i => gauss σ.1 (u.1 i)) fun i => conv (gauss s (u.2 i)) (gauss 240 0)) g := by
    simp only [around, mean_indep₂, ← conv_each]
    rw [mean_comm]
    refine congrArg _ (funext fun a => ?_)
    simp only [conv, mean_bind', mean_pure']
    exact congrArg _ (funext fun m => (mean_each_shift (s := fun _ => 240) (fun _ => by norm_num) m fun y => g (a, y)).symm)
  have k : (1 : ℝ≥0∞) ^ 1280 * ENNReal.ofReal ((1 + delta 3) / (1 - delta 3)) ^ 1536 ≤ 1 + .ofReal 0.00001 := by
    rw [one_pow, one_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num)]
    refine (pow_le_pow_left' (ENNReal.ofReal_le_ofReal factor_le.1) _).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) ((add_comm ..).trans_le (add_one_le_exp _)) _).trans ?_)
    rw [← exp_nat_mul]
    exact (exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num)
  rw [e]
  exact ⟨((ratioLe_indep₂ (fun _ => .refl _) fun i => (h i).2).mono k).mean_le g,
    ((ratioLe_indep₂ (fun _ => .refl _) fun i => (h i).1).mono k).mean_le g⟩

theorem total_le {ε η : ℝ≥0∞} (e : ε = .ofReal (2⁻¹ ^ 14)) (h : η = .ofReal 0.00001) :
    η + η * (1 + ε) + (ε * (3 + 2 * ε) + (1 + (1 + ε) ^ 2) * (1536 * .ofReal 7.5e-7) + .ofReal 0.00031) ≤ .ofReal 0.003 := by
  subst e h
  rw [ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by norm_num)]
  simp (disch := first | finiteness | positivity) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal,
    ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

theorem _root_.Glaze.Game.Signing.split : Split := by
  intro A hA σ u t β mark E L h1 h2 h3 cut
  choose b cut using cut
  simp only [fun j => mean_fst σ u j fun x => ind (L j x)]
  set l := ∑ j, mean (gauss σ.1 (u.1 j)) fun x => ind (L j x)
  rcases le_total 1 l with hl | hl
  · rw [tsub_eq_zero_of_le hl, mul_zero, mul_zero]; exact zero_le
  have sq : 19300 ^ 2 ≤ σ.2 ^ 2 := by gcongr
  have hs : 19298 ≤ √(σ.2 ^ 2 - 240 ^ 2) := le_sqrt_of_sq_le (by linarith)
  have hs' : √(σ.2 ^ 2 - 240 ^ 2) ≤ 23500 := (sqrt_le_iff.2 ⟨by linarith, by linarith⟩).trans h3
  have mix := blend hs (by linarith) h3 (by rw [sq_sqrt (by linarith)]; ring) u
  set s := √(σ.2 ^ 2 - 240 ^ 2)
  set p := Common.unif (Common.Vec 6 Fq) t
  set ε := ENNReal.ofReal (2⁻¹ ^ 14) with e
  set η := ENNReal.ofReal 0.00001 with e'
  let M := each _ fun i => gauss s (u.2 i)
  let N (m : Common.Vec 6 ℤ) := around (σ.1, 240) (u.1, fun i => m i)
  let f (y : Pair) := ind (E fun i => mark i (y.2 i))
  let g (y : Pair) := ind (image A y = t) * ind ((E fun i => mark i (y.2 i)) ∧ ∀ j, ¬ L j (y.1 j))
  have small (m) : mean (N m) f * (1 - l) ≤ 1 := mul_le_one' (mean_ind_le_one ..) tsub_le_self
  have all (m) : p * (mean (N m) f * (1 - l)) ≤ mean (N m) g + p * (ε * (3 + 2 * ε) + (1 + (1 + ε) ^ 2) *
      (∑ i, mean (gauss 240 (m i)) fun y => ind (Moves (mark i) (b i) (m i) y)) + ind ¬ Few (near b m)) := by
    by_cases few : Few (near b m)
    · rw [ind_neg (not_not_intro few), add_zero]; exact at_centre hA _ h1 _ b m few mark E L hl
    · rw [ind_pos few]; exact le_add_left (mul_le_mul' le_rfl ((small m).trans le_add_self))
  have avg := mean_mono M fun m _ => all m
  simp only [mean_add, mean_mul, mean_mul_const, mean_const, mean_sum] at avg
  have far : ∑ i, mean M (fun m => mean (gauss 240 (m i)) fun y => ind (Moves (mark i) (b i) (m i) y)) ≤ 1536 * .ofReal 7.5e-7 := by
    refine (sum_le_card_nsmul _ _ _ fun i _ => (mean_each_coord _ i fun m : ℤ => mean (gauss 240 m) fun y => ind (Moves (mark i) (b i) m y)).trans_le
      (moves_le hs hs' (cut i))).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have one : mean M (fun m => mean (N m) f) * (1 - l) ≤ 1 := by rw [← mean_mul_const]; exact mean_le_one _ small
  calc _ ≤ p * ((1 + η) * mean M (fun m => mean (N m) f) * (1 - l)) := by gcongr; exact (mix f).1
    _ = p * (mean M (fun m => mean (N m) f) * (1 - l)) + η * p * (mean M (fun m => mean (N m) f) * (1 - l)) := by ring
    _ ≤ (1 + η) * mean (around σ u) g + p * (ε * (3 + 2 * ε) + (1 + (1 + ε) ^ 2) * (1536 * .ofReal 7.5e-7) + .ofReal 0.00031) + η * p * 1 := by
        refine add_le_add (avg.trans ?_) (mul_le_mul' le_rfl one)
        gcongr
        exacts [(mix g).2, many_le hs u.2 b]
    _ ≤ mean (around σ u) g + η * ((1 + ε) * p) +
        p * (ε * (3 + 2 * ε) + (1 + (1 + ε) ^ 2) * (1536 * .ofReal 7.5e-7) + .ofReal 0.00031) + η * p * 1 := by
        rw [add_mul, one_mul]; gcongr; exact image_le hA h1 (by linarith) _
    _ = mean (around σ u) g + p * _ := by ring_nf
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl (total_le e e'))

end Glaze.Game.Signing.Apart
