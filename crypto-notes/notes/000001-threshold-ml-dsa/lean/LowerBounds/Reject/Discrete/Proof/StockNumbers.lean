import LowerBounds.Reject.Discrete.Proof.TiltBound
import LowerBounds.Reject.Discrete.Proof.Numbers
import LowerBounds.Reject.Discrete.Proof.Stock
/-! # The counts for stock key parts, with a tilt of 5.8 deviations -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open Real Finset
open Gauss (Weights discount col_sq exp_nat_le)
open scoped ENNReal

/-- The weights: 1/200 on the first block and 199/200 on the second. -/
def weightStock (r : Fin 11) : ℝ := if r.val < 5 then 1 / 1000 else 199 / 1200

theorem weightsStock : Weights (256 : ℕ) 49 weightStock := by
  refine ⟨fun r => ?_, ?_, fun r => ?_⟩
  · unfold weightStock; split_ifs <;> norm_num
  · simp [weightStock, Fin.sum_univ_succ]; norm_num
  · unfold weightStock; split_ifs <;> norm_num

theorem le_prodStock {f : Fin 11 → ℝ} {a f₁ f₂ : ℝ} (hf : ∀ r, f r = if r.val < 5 then f₁ else f₂) (h1 : 0 < f₁)
    (h2 : 0 < f₂) (h : a ^ 200 ≤ f₁ * f₂ ^ 199) : a ≤ ∏ r, f r ^ weightStock r := by
  have e : ∏ r, f r ^ weightStock r = (f₁ ^ (1 / 1000 : ℝ)) ^ 5 * (f₂ ^ (199 / 1200 : ℝ)) ^ 6 := by
    rw [prod_congr rfl (g := fun r => if r.val < 5 then f₁ ^ (1 / 1000 : ℝ) else f₂ ^ (199 / 1200 : ℝ)) fun r _ => by
      rw [hf, weightStock]; split_ifs <;> rfl, prod_ite, prod_const, prod_const,
      show #{r : Fin 11 | r.val < 5} = 5 by decide, show #{r : Fin 11 | ¬r.val < 5} = 6 by decide]
  refine le_of_pow_le_pow_left₀ (n := 200) (by norm_num) (by rw [e]; positivity) (h.trans (le_of_eq ?_))
  rw [e, mul_pow, ← pow_mul, ← pow_mul, ← rpow_natCast (_ ^ (1 / 1000 : ℝ)), ← rpow_natCast (_ ^ (199 / 1200 : ℝ)),
    ← rpow_mul h1.le, ← rpow_mul h2.le, ← rpow_natCast f₂]
  norm_num

theorem discountStock : 0.9368 ≤ discount (256 : ℕ) 49 weightStock :=
  le_prodStock (f₁ := 1 - 98 / 256000) (f₂ := 1 - 98 * 199 / (1200 * 256))
    (fun r => by unfold weightStock; split_ifs <;> norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem tilt_gain : √(1 / 2 ^ 64 : ℝ) * (1 + exp (5.8 ^ 2 / 2)) ≤ 0.004699 := by
  have h3 : exp ((5.8 : ℝ) ^ 2 / 2) ≤ 2.7182818286 ^ 16 * 2.27065 := by
    rw [show (5.8 : ℝ) ^ 2 / 2 = (16 : ℕ) + 0.82 by norm_num, exp_add]
    exact mul_le_mul (exp_nat_le 16) (exp_small_le (by norm_num) (by norm_num) (by norm_num)) (exp_pos _).le
      (by norm_num)
  rw [show (1 / 2 ^ 64 : ℝ) = (1 / 2 ^ 32) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  calc (1 / 2 ^ 32 : ℝ) * (1 + exp (5.8 ^ 2 / 2)) ≤ 1 / 2 ^ 32 * (1 + 2.7182818286 ^ 16 * 2.27065) := by gcongr
    _ ≤ _ := by norm_num

variable {T : ℕ} {D : Type} {M : Model T 11 256 D}

theorem attemptsStock (h : Mldsa65 (2 ^ 19) M) (hs : StockKeys M) (hk : M.KeyFree (1 / 2 ^ 64)) (hT : T ≤ 17)
    {s κ k a₁ a₂ E N : ℝ} (hs2 : s ^ 2 ≤ T) (hκ0 : 0 < κ) (hκ2 : κ ≤ 2 / 3) (hκ : κ ≤ 5.8 * 0.9368 * s * 0.02891)
    (hk0 : 0 ≤ k) (hkκ : k + 9 / 32 * κ * 0.06747 + 0.000001 ≤ κ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h₁ : 27 / 8 * T * (256 * 49 * (20 / 3) / (2 ^ 19) ^ 2) / (1 / 1000) ≤ a₁ ^ 2)
    (h₂ : 27 / 8 * T * (256 * 49 * (20 / 3) / 24500 ^ 2) / (199 / 1200) ≤ a₂ ^ 2)
    (hE : 1 + T * 0.00072858 + (T * 0.00072858) ^ 2 / 2 + (T * 0.00072858) ^ 3 / 6 + (T * 0.00072858) ^ 4 / 24 +
      (T * 0.00072858) ^ 5 / 100 ≤ E) (hN : 0 < N)
    (hc : (((∑ i ∈ range 8, k ^ i / i.factorial)⁻¹ + 4.67 * 0.205 * 5.8 ^ 3 / 256 *
      (5 * ((1 / 1000) ^ 2 * a₁) + 6 * ((199 / 1200) ^ 2 * a₂)) + (E - 1)) * 1.000001 / (1 - 0.004699) ^ 2) ^ T ≤ 1 / N) :
    M.passHonest ≤ ENNReal.ofReal (1 / N) := by
  have hx := tilt_gain
  have hd := discountStock
  have hT' : (T : ℝ) ≤ 17 := by exact_mod_cast hT
  have hT0 := Nat.cast_nonneg (α := ℝ) T
  have h2 : √(20 / 3 : ℝ) ^ 2 = 20 / 3 := sq_sqrt (by norm_num)
  have hsh : ∀ r, M.shiftSq 49 (fun _ => √(20 / 3)) r =
      if r.val < 5 then 256 * 49 * (20 / 3) / (2 ^ 19) ^ 2 else 256 * 49 * (20 / 3) / 24500 ^ 2 := fun r => by
    rw [Model.shiftSq, h.2.2.1, h2]; beta_reduce; split_ifs <;> norm_num
  have main := tiltBound_holds T 11 256 D M 49 0.205 (1 / 2 ^ 64) 0.02891 5.8 κ (fun _ => √(20 / 3)) weightStock h.1
    h.2.1 (by norm_num) (challengesOk65 h) (fun d b => by
      obtain ⟨c, hc, e⟩ := h.2.2.2 d
      simp only [e]; exact (col_sq hc b).le) weightsStock (fun r => by unfold weightStock; split_ifs <;> norm_num)
    (fun _ => by positivity) (by norm_num) (fun j r => hs j r ▸ stockTilt_holds)
    (le_prodStock (f₁ := 256 * 49 * (20 / 3) / (2 ^ 19) ^ 2 / (1 / 1000)) (f₂ := 256 * 49 * (20 / 3) / 24500 ^ 2 / (199 / 1200))
      (fun r => by rw [hsh, weightStock]; split_ifs <;> rfl) (by norm_num) (by norm_num) (by norm_num))
    (fun r => by rw [h.2.2.1, h2]; beta_reduce; split_ifs <;> nlinarith) (by norm_num) hk (by norm_num) (by linarith) hκ0 hκ2
    (hκ.trans (by
      have : s ≤ √T := le_sqrt_of_sq_le hs2
      calc 5.8 * 0.9368 * s * 0.02891 ≤ 5.8 * 0.9368 * √T * 0.02891 := by gcongr
        _ ≤ _ := by gcongr))
  refine main.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hc))
  have p1 : exp (-κ + 9 / 32 * κ * (1 / discount (256 : ℕ) 49 weightStock - 1) + 3 * T * ∑ r, 1 / M.width r ^ 2) ≤
      (∑ i ∈ range 8, k ^ i / i.factorial)⁻¹ := by
    have q1 : 1 / discount (256 : ℕ) 49 weightStock - 1 ≤ 0.06747 := by
      rw [sub_le_iff_le_add, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd)]; linarith
    have q2 : ∑ r, 1 / M.width r ^ 2 = 5 / (2 ^ 19) ^ 2 + 6 / 24500 ^ 2 := by
      rw [h.2.2.1]; simp [Fin.sum_univ_succ]; norm_num
    have q3 : 9 / 32 * κ * (1 / discount (256 : ℕ) 49 weightStock - 1) ≤ 9 / 32 * κ * 0.06747 := by gcongr
    refine (exp_le_exp.2 (show _ ≤ -k by rw [q2]; nlinarith)).trans ?_
    rw [exp_neg]
    exact inv_anti₀ (sum_pos' (fun i _ => by positivity) ⟨0, by simp, by simp⟩) (Real.sum_le_exp_of_nonneg hk0 8)
  have p2 : ∑ r, weightStock r ^ 2 * √(27 / 8 * T * M.shiftSq 49 (fun _ => √(20 / 3)) r / weightStock r) ≤
      5 * ((1 / 1000) ^ 2 * a₁) + 6 * ((199 / 1200) ^ 2 * a₂) := by
    refine (sum_le_sum (g := fun r => if r.val < 5 then (1 / 1000) ^ 2 * a₁ else (199 / 1200) ^ 2 * a₂)
      fun r _ => ?_).trans (le_of_eq ?_)
    · rw [hsh, weightStock]
      split_ifs
      · exact mul_le_mul_of_nonneg_left (sqrt_le_iff.2 ⟨ha₁, h₁⟩) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (sqrt_le_iff.2 ⟨ha₂, h₂⟩) (by norm_num)
    · rw [sum_ite, sum_const, sum_const, show #{r : Fin 11 | r.val < 5} = 5 by decide,
        show #{r : Fin 11 | ¬r.val < 5} = 6 by decide]; simp
  have p3 : exp (0.87 * T * ∑ r, M.shiftSq 49 (fun _ => √(20 / 3)) r) ≤ E := by
    refine le_trans (exp_le_exp.2 ?_) (exp_small_le (x := T * 0.00072858) (by positivity) (by linarith) hE)
    simp only [hsh]
    rw [sum_ite, sum_const, sum_const, show #{r : Fin 11 | r.val < 5} = 5 by decide,
      show #{r : Fin 11 | ¬r.val < 5} = 6 by decide, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; nlinarith
  have p4 : exp (((11 : ℕ) : ℝ) * (256 : ℕ) / 2 ^ 112) ≤ 1.000001 :=
    exp_small_le (by positivity) (by norm_num) (by norm_num)
  have p5 : 1 ≤ exp (0.87 * T * ∑ r, M.shiftSq 49 (fun _ => √(20 / 3)) r) :=
    one_le_exp (by unfold Model.shiftSq; positivity)
  have h1 : 0 < 1 - √(1 / 2 ^ 64 : ℝ) * (1 + exp (5.8 ^ 2 / 2)) := by linarith
  have p6 := sub_nonneg.2 p5
  have p7 := sub_nonneg.2 (p5.trans p3)
  unfold Model.keeps
  refine pow_le_pow_left₀ (by positivity) ?_ T
  push_cast at *
  gcongr

theorem attemptsStockKeys_holds : AttemptsStockKeys := by
  have e : ∀ N : ℕ, 0 < N → ENNReal.ofReal (1 / (N : ℝ)) = 1 / (N : ℝ≥0∞) := fun N hN => by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  refine fun D => ⟨fun M h hs hk => ?_, fun M h hs hk => ?_, fun M h hs hk => ?_⟩
  · refine (attemptsStock h hs hk (by norm_num) (s := 3) (κ := 0.4712) (k := 0.4622) (a₁ := 0.0962) (a₂ := 0.15975)
      (E := 1.00658) (N := (40 : ℕ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (e 40 (by norm_num)).le <;>
    norm_num [sum_range_succ, Nat.factorial]
  · refine (attemptsStock h hs hk (by norm_num) (s := 3.6055) (κ := 0.5663) (k := 0.5555) (a₁ := 0.1156) (a₂ := 0.192)
      (E := 1.00952) (N := (580 : ℕ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (e 580 (by norm_num)).le <;>
    norm_num [sum_range_succ, Nat.factorial]
  · refine (attemptsStock h hs hk (by norm_num) (s := 4.1231) (κ := 0.6476) (k := 0.6353) (a₁ := 0.1322) (a₂ := 0.21955)
      (E := 1.012465) (N := (12000 : ℕ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (e 12000 (by norm_num)).le <;>
    norm_num [sum_range_succ, Nat.factorial]

end LowerBounds.Reject.Discrete
