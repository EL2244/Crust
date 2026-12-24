import LowerBounds.Reject.Discrete.Proof.Bound
import LowerBounds.Reject.Gauss.Proof.Numbers
/-! # The constants at ML-DSA-65's numbers, with `σ = 0.7` and the cut `K = 7.9` -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open Real Finset
open Gauss (level rarity discount level_pos weight65 weights65 discount65 le_prod65 log_le_of_pow hard_line
  negacyclic_ok row_sq exp_nat_le width65 Hard)
open scoped ENNReal

theorem ripple_num : ripple 0.7 ≤ 0.0000631 := by
  have h1 : ripple 0.7 ≤ exp (-((9 : ℕ) * 1 + 0.6722)) :=
    exp_le_exp.2 (by push_cast; nlinarith [Common.Gauss.pi_sq_gt])
  refine h1.trans ?_
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num), exp_add, exp_nat_mul]
  have h2 := Real.sum_le_exp_of_nonneg (x := 0.6722) (by norm_num) 8
  have h3 : (2.7182818283 : ℝ) ^ 9 ≤ exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 9
  refine le_trans ?_ (mul_le_mul h3 h2 (by positivity) (by positivity))
  simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem exp_small_le {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 ≤ y) : exp x ≤ y := by
  refine (Real.exp_bound' h0 h1 (n := 5) (by norm_num)).trans (le_trans (le_of_eq ?_) h)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring

theorem drift_num : drift ((11 : ℕ) * (256 : ℕ)) 0.7 1.41 ≤ 0.01743 := by
  have h1 : √(((11 : ℕ) * (256 : ℕ) : ℝ) / (1.41 ^ 2 - 0.7 ^ 2)) ≤ 43.36 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h2 := ripple_num
  calc drift ((11 : ℕ) * (256 : ℕ)) 0.7 1.41 ≤ 13 * 0.0000631 * 0.7 ^ 2 * 43.36 := by unfold drift; gcongr
    _ ≤ _ := by norm_num

theorem gain_num : gain (1 / 2 ^ 64) 7.9 ((11 : ℕ) * (256 : ℕ)) 0.7 ≤ 0.007521 := by
  have h1 : √(2 * π) ≤ 2.50663 := sqrt_le_iff.2 ⟨by norm_num, by have := pi_lt_d6; norm_num at this ⊢; linarith⟩
  have h2 : blur ((11 : ℕ) * (256 : ℕ)) 0.7 ≤ 1.453 := by
    refine le_trans (exp_le_exp.2 ?_) (exp_small_le (x := 0.37315) (by norm_num) (by norm_num) (by norm_num))
    push_cast; linarith [ripple_num]
  have h3 : exp ((7.9 : ℝ) ^ 2 / 2) ≤ 2.7182818286 ^ 31 * 1.2276 := by
    rw [show (7.9 : ℝ) ^ 2 / 2 = (31 : ℕ) + 0.205 by norm_num, exp_add]
    exact mul_le_mul (exp_nat_le 31) (exp_small_le (by norm_num) (by norm_num) (by norm_num)) (exp_pos _).le
      (by norm_num)
  have h4 : rarity 7.9 * blur ((11 : ℕ) * (256 : ℕ)) 0.7 ≤ 32300000 ^ 2 := by
    have : 0 < blur ((11 : ℕ) * (256 : ℕ)) 0.7 := exp_pos _
    calc rarity 7.9 * blur ((11 : ℕ) * (256 : ℕ)) 0.7
        ≤ (7.9 + 1 / 7.9) * 2.50663 * (2.7182818286 ^ 31 * 1.2276) * 1.453 := by unfold rarity; gcongr
      _ ≤ _ := by norm_num
  have h5 : √(1 / 2 ^ 64 : ℝ) = 1 / 2 ^ 32 := by
    rw [show (1 / 2 ^ 64 : ℝ) = (1 / 2 ^ 32) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have h6 := sqrt_le_iff.2 ⟨(by norm_num : (0 : ℝ) ≤ 32300000), h4⟩
  rw [gain, h5]
  calc _ ≤ 1 / 2 ^ 32 * (1 + 32300000 : ℝ) := by gcongr
    _ ≤ _ := by norm_num

theorem log_cut {A a ρ : ℝ} (hA : 0 < A) (ha : 1 ≤ a) (h : a ≤ ρ) :
    log (A * (1 - 0.7 ^ 2 / a ^ 2)) + 2 * log ρ ≤ log (A * (ρ ^ 2 - 0.7 ^ 2)) := by
  have h0 : 0 < ρ := by linarith
  have h1 : 0.7 ^ 2 / a ^ 2 ≤ (0.7 : ℝ) ^ 2 := div_le_self (by norm_num) (one_le_pow₀ ha)
  have h2 : 0 < 1 - 0.7 ^ 2 / a ^ 2 := by linarith
  rw [← log_rpow h0, ← log_mul (by positivity) (by positivity), rpow_two]
  refine log_le_log (by positivity) ?_
  have h3 : 0.7 ^ 2 ≤ 0.7 ^ 2 / a ^ 2 * ρ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; gcongr
  nlinarith

theorem wide_case {ρ₁ ρ₂ a₁ a₂ : ℝ} (hh : Hard ρ₂ ρ₁) (h1 : 1 ≤ a₁) (h2 : 1 ≤ a₂) (h3 : a₁ ≤ ρ₁) (h4 : a₂ ≤ ρ₂)
    (num : ((0.01853 : ℝ) ^ 2) ^ 28 ≤ ((256 * 49 / 124000 ^ 2 / (11 / 140) * (1 - 0.7 ^ 2 / a₁ ^ 2)) ^ 11 *
      (256 * 49 / 24500 ^ 2 / (17 / 168) * (1 - 0.7 ^ 2 / a₂ ^ 2)) ^ 17 * (6.3 ^ 22 * 1.41 ^ 34)) ^ 1) :
    28 * log (0.01853 ^ 2) ≤ 11 * log (256 * 49 / 124000 ^ 2 / (11 / 140) * (ρ₁ ^ 2 - 0.7 ^ 2)) +
      17 * log (256 * 49 / 24500 ^ 2 / (17 / 168) * (ρ₂ ^ 2 - 0.7 ^ 2)) := by
  have p : ∀ a : ℝ, 1 ≤ a → 0 < 1 - 0.7 ^ 2 / a ^ 2 := fun a ha => by
    have : 0.7 ^ 2 / a ^ 2 ≤ (0.7 : ℝ) ^ 2 := div_le_self (by norm_num) (one_le_pow₀ ha)
    linarith
  have p1 := p a₁ h1
  have p2 := p a₂ h2
  have := log_le_of_pow (by norm_num) num
  rw [log_mul (by positivity) (by norm_num), log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by norm_num), log_pow _ 11, log_pow _ 17, log_pow _ 22, log_pow _ 34] at this
  have c1 := log_cut (A := 256 * 49 / 124000 ^ 2 / (11 / 140)) (by norm_num) h1 h3
  have c2 := log_cut (A := 256 * 49 / 24500 ^ 2 / (17 / 168)) (by norm_num) h2 h4
  have line := hard_line hh
  push_cast at this; linarith

theorem second_ge {ρ₁ ρ₂ a t : ℝ} (hh : Hard ρ₂ ρ₁) (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (ha : ρ₁ ≤ a) (ht : 0 < t)
    (num : (a ^ 11 * t ^ 17) ^ 1 ≤ ((6.3 : ℝ) ^ 11 * 1.41 ^ 17) ^ 1) : t ≤ ρ₂ := by
  have h0 : 0 < a := h1.trans_le ha
  have := log_le_of_pow (by positivity) num
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by norm_num), log_pow, log_pow, log_pow,
    log_pow] at this
  have line := hard_line hh
  have := log_le_log h1 ha
  rw [← log_le_log_iff ht h2]; push_cast at *; linarith

variable {T : ℕ} {D : Type} {M : Model T 11 256 D}

theorem challengesOk65 {σ₁ : ℝ} (h : Mldsa65 σ₁ M) : M.ChallengesOk 49 := fun d => by
  obtain ⟨c, hc, e⟩ := h.2.2.2 d
  simp only [e]
  exact ⟨by simp [row_sq hc], (negacyclic_ok hc).2⟩

/-- Hard key parts of width at least 1.41 are wide, with `b₀ = 0.01853`. -/
theorem wide65 (h : Mldsa65 124000 M) (hk : HardKeys M) : ∃ ρ, M.Wide ρ 49 0.7 1.41 weight65 0.01853 := by
  have hw : M.width = width65 := h.2.2.1
  choose ρ₁ ρ₂ h1 h2 hh hkey using hk
  obtain ⟨ρ, hs⟩ : ∃ ρ : Fin T → Fin 11 → ℝ, ∀ j r, ρ j r = if r.val < 5 then ρ₁ j else ρ₂ j := ⟨_, fun _ _ => rfl⟩
  refine ⟨ρ, fun j => ?_⟩
  replace h1 := h1 j
  replace h2 := h2 j
  replace hh := hh j
  replace hs := hs j
  replace hkey := hkey j
  generalize ρ₁ j = ρ₁ at *
  generalize ρ₂ j = ρ₂ at *
  have hlo : ∀ r, 1.41 ≤ ρ j r := fun r => by rw [hs]; split_ifs <;> assumption
  refine ⟨fun r => by rw [hkey, hs], hlo, le_prod65 (fun r => ?_) (by norm_num) ?_⟩
  · have : 0 < ρ j r ^ 2 - 0.7 ^ 2 := by nlinarith [hlo r]
    rw [hw]; unfold weight65 width65; split_ifs <;> positivity
  have e1 : ∑ r : Fin 11 with r.val < 5,
      log ((256 : ℕ) * 49 * (ρ j r ^ 2 - 0.7 ^ 2) / M.width r ^ 2 / weight65 r) =
      5 * log (256 * 49 / 124000 ^ 2 / (11 / 140) * (ρ₁ ^ 2 - 0.7 ^ 2)) := by
    rw [sum_congr rfl (g := fun _ => log (256 * 49 / 124000 ^ 2 / (11 / 140) * (ρ₁ ^ 2 - 0.7 ^ 2))) fun r hr => by
      rw [hw, hs, weight65, width65, if_pos (mem_filter.1 hr).2, if_pos (mem_filter.1 hr).2,
        if_pos (mem_filter.1 hr).2]
      congr 1; push_cast; ring]
    rw [sum_const, show #{r : Fin 11 | r.val < 5} = 5 by decide]; simp
  have e2 : ∑ r : Fin 11 with 5 ≤ r.val,
      log ((256 : ℕ) * 49 * (ρ j r ^ 2 - 0.7 ^ 2) / M.width r ^ 2 / weight65 r) =
      6 * log (256 * 49 / 24500 ^ 2 / (17 / 168) * (ρ₂ ^ 2 - 0.7 ^ 2)) := by
    rw [sum_congr rfl (g := fun _ => log (256 * 49 / 24500 ^ 2 / (17 / 168) * (ρ₂ ^ 2 - 0.7 ^ 2))) fun r hr => by
      rw [hw, hs, weight65, width65, if_neg (not_lt.2 (mem_filter.1 hr).2), if_neg (not_lt.2 (mem_filter.1 hr).2),
        if_neg (not_lt.2 (mem_filter.1 hr).2)]
      congr 1; push_cast; ring]
    rw [sum_const, show #{r : Fin 11 | 5 ≤ r.val} = 6 by decide]; simp
  rw [e1, e2]
  have p1 : 0 < ρ₁ := by linarith
  have p2 : 0 < ρ₂ := by linarith
  rcases le_total 5 ρ₁ with c1 | c1
  · linarith [wide_case hh (by norm_num) (by norm_num) c1 h2 (by norm_num)]
  rcases le_total 2.5 ρ₁ with c2 | c2
  · linarith [wide_case hh (by norm_num) (by norm_num) c2
      (second_ge (t := 1.63) hh p1 p2 c1 (by norm_num) (by norm_num)) (by norm_num)]
  · linarith [wide_case hh (by norm_num) (by norm_num) h1
      (second_ge (t := 2.56) hh p1 p2 c2 (by norm_num) (by norm_num)) (by norm_num)]

theorem attempts65 (h : Mldsa65 124000 M) (hh : HardKeys M) (hk : M.KeyFree (1 / 2 ^ 64)) (hT0 : 1 ≤ T) (hT : T ≤ 17) {s κ k N : ℝ}
    (hs2 : s ^ 2 ≤ 0.96465 * T) (hk0 : 0 ≤ k) (hκ2 : κ ≤ 3 / 2)
    (hκ : κ ≤ level 7.9 * (1 - 0.01743 / 7.9) * s * 0.01853) (hkκ : k + T * 0.000108 ≤ κ) (hN : 0 < N)
    (hc : N ≤ ((∑ i ∈ range 8, k ^ i / i.factorial) * (1 - 0.007521) ^ 2) ^ T) :
    M.passHonest ≤ ENNReal.ofReal (1 / N) := by
  have hx := gain_num
  have hν := drift_num
  have hL := level_pos (K := 7.9) (by norm_num)
  have hT0' : (1 : ℝ) ≤ T := by exact_mod_cast hT0
  have hT' : (T : ℝ) ≤ 17 := by exact_mod_cast hT
  have hs' : s ≤ √(discount (256 : ℕ) 49 weight65 * T) :=
    le_sqrt_of_sq_le (hs2.trans (by gcongr; exact discount65))
  have hβ : 1 - 0.01743 / 7.9 ≤ 1 - drift ((11 : ℕ) * (256 : ℕ)) 0.7 1.41 / 7.9 := by gcongr
  obtain ⟨ρ, hρ⟩ := wide65 h hh
  have main := lowerBound_holds T 11 256 D M ρ 49 0.7 1.41 (1 / 2 ^ 64) 0.01853 7.9 κ weight65 h.1 h.2.1 (by norm_num)
    (challengesOk65 h) weights65 (by norm_num) hρ (by norm_num) hk (by norm_num) (by norm_num)
    (fun r => by rw [h.2.2.1]; beta_reduce; split_ifs <;> nlinarith) (by linarith) (by linarith) (by linarith) hκ2
    (hκ.trans (by
      have : (0 : ℝ) ≤ 1 - 0.01743 / 7.9 := by norm_num
      have h2 := this.trans hβ
      calc _ ≤ level 7.9 * (1 - 0.01743 / 7.9) * √(discount (256 : ℕ) 49 weight65 * T) * 0.01853 := by gcongr
        _ ≤ _ := by gcongr))
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  have he : M.extra 49 0.7 ≤ T * 0.000108 := by
    have : ∑ r, 1 / M.width r ^ 2 = 5 / 124000 ^ 2 + 6 / 24500 ^ 2 := by
      rw [h.2.2.1]; simp [Fin.sum_univ_succ]; norm_num
    rw [Model.extra, this]; push_cast; nlinarith
  have h1 : 0 < 1 - gain (1 / 2 ^ 64) 7.9 ((11 : ℕ) * (256 : ℕ)) 0.7 := by linarith
  have h2 : exp (M.extra 49 0.7 - κ) ≤ exp (-k) := exp_le_exp.2 (by linarith)
  refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h2 (by positivity)) T).trans ?_
  rw [exp_neg, ← one_div, div_div, div_pow, one_pow]
  refine one_div_le_one_div_of_le hN (hc.trans (pow_le_pow_left₀ (by positivity) ?_ T))
  gcongr
  exact Real.sum_le_exp_of_nonneg hk0 8

theorem attemptsMldsa65_holds : AttemptsMldsa65 := by
  have e : ∀ N : ℕ, 0 < N → ENNReal.ofReal (1 / (N : ℝ)) = 1 / (N : ℝ≥0∞) := fun N hN => by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  refine fun D => ⟨fun M h hh hk => ?_, fun M h hh hk => ?_, fun M h hh hk => ?_⟩
  · refine (attempts65 h hh hk (by norm_num) (by norm_num) (s := 2.9464) (κ := 0.437) (k := 0.436) (N := (44 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by unfold level; norm_num) (by norm_num) (by norm_num) ?_).trans
      (e 44 (by norm_num)).le
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  · refine (attempts65 h hh hk (by norm_num) (by norm_num) (s := 3.5412) (κ := 0.5252) (k := 0.5237) (N := (740 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by unfold level; norm_num) (by norm_num) (by norm_num) ?_).trans
      (e 740 (by norm_num)).le
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  · refine (attempts65 h hh hk (by norm_num) (by norm_num) (s := 4.0495) (κ := 0.6006) (k := 0.5987) (N := (20000 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by unfold level; norm_num) (by norm_num) (by norm_num) ?_).trans
      (e 20000 (by norm_num)).le
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

end LowerBounds.Reject.Discrete
