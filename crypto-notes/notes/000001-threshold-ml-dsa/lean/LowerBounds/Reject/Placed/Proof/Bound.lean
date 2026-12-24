import LowerBounds.Reject.Placed.Statement
import LowerBounds.Reject.Discrete.Proof.StockNumbers
/-! # The bounds at the widths of a row

For stock key parts every term of the bound reads the row through `β = 256 · 49 · (20/3) / V` alone, the squared shift of one polynomial of the
second block in widths of a piece. -/
noncomputable section
namespace LowerBounds.Reject.Placed
open Real Finset LowerBounds.Reject.Discrete
open Gauss (Weights discount col_sq row_sq negacyclic_ok level weight65 weights65 discount65 le_prod65)
open scoped ENNReal

variable {T : ℕ}

theorem atLeast {V N : ℝ} (hV : 10 ^ 7 ≤ V) (hT : 0 < T) {ν κ k a₁ a₂ q E : ℝ} (hν0 : 0 ≤ ν)
    (hν : (ν ^ 2) ^ 200 ≤ 256 * 49 * (20 / 3) / (32 * V) / (1 / 1000) * (256 * 49 * (20 / 3) / V / (199 / 1200)) ^ 199)
    (hκ0 : 0 < κ) (hκ2 : κ ≤ 2 / 3) (hκ : κ ≤ 5.8 * 0.9368 * ν) (hk0 : 0 ≤ k)
    (hkκ : k + 9 / 32 * κ * 0.06747 + 0.000002 ≤ κ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h₁ : 27 / 8 * (256 * 49 * (20 / 3) / (32 * V)) / (1 / 1000) ≤ a₁ ^ 2)
    (h₂ : 27 / 8 * (256 * 49 * (20 / 3) / V) / (199 / 1200) ≤ a₂ ^ 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : 0.87 * (5 * (256 * 49 * (20 / 3) / (32 * V)) + 6 * (256 * 49 * (20 / 3) / V)) ≤ q)
    (hE : 1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24 + q ^ 5 / 100 ≤ E)
    (hc : (((∑ i ∈ range 8, k ^ i / i.factorial)⁻¹ + 4.67 * 0.205 * 5.8 ^ 3 / 256 *
      (5 * ((1 / 1000) ^ 2 * a₁) + 6 * ((199 / 1200) ^ 2 * a₂)) + (E - 1)) * 1.000001 / (1 - 0.004699) ^ 2) ^ T ≤ 1 / N) :
    AtLeast T V stock N := by
  intro D M hrow ht hP hk
  have hx := tilt_gain
  have hd := discountStock
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV
  have h2 : √(20 / 3 : ℝ) ^ 2 = 20 / 3 := sq_sqrt (by norm_num)
  have hw : ∀ r, M.width r ^ 2 = if r.val < 5 then 32 * V * T else V * T := fun r => by
    rw [hrow.1]; beta_reduce; split_ifs <;> exact sq_sqrt (by positivity)
  have hsh : ∀ r, M.shiftSq 49 (fun _ => √(20 / 3)) r =
      if r.val < 5 then 256 * 49 * (20 / 3) / (32 * V) / T else 256 * 49 * (20 / 3) / V / T := fun r => by
    rw [Model.shiftSq, hw, h2]; split_ifs <;> (push_cast; field_simp)
  have hC : M.ChallengesOk 49 := fun d => by
    obtain ⟨c, hc, e⟩ := hrow.2.2 d
    simp only [e]
    exact ⟨by simp [row_sq hc], (negacyclic_ok hc).2⟩
  have hs : √(T : ℝ) ≠ 0 := (sqrt_pos.2 hT0).ne'
  have main := tiltBound_holds T 11 256 D M 49 0.205 (1 / 2 ^ 64) (ν / √T) 5.8 κ (fun _ => √(20 / 3)) weightStock ht
    hP (by norm_num) hC (fun d b => by
      obtain ⟨c, hc, e⟩ := hrow.2.2 d
      simp only [e]; exact (col_sq hc b).le) weightsStock (fun r => by unfold weightStock; split_ifs <;> norm_num)
    (fun _ => by positivity) (by norm_num) (fun j r => by rw [hrow.2.1 j]; exact stockTilt_holds)
    (le_prodStock (f₁ := 256 * 49 * (20 / 3) / (32 * V) / T / (1 / 1000)) (f₂ := 256 * 49 * (20 / 3) / V / T / (199 / 1200))
      (fun r => by rw [hsh, weightStock]; split_ifs <;> rfl) (by positivity) (by positivity) (by
        rw [div_pow, sq_sqrt hT0.le, div_pow, div_right_comm _ (T : ℝ), div_right_comm _ (T : ℝ), div_pow _ (T : ℝ),
          div_mul_div_comm, ← pow_succ']
        exact div_le_div_of_nonneg_right hν (by positivity)))
    (fun r => by rw [hw, h2]; split_ifs <;> nlinarith) (by norm_num) hk (by norm_num) (by linarith) hκ0 hκ2
    (hκ.trans (by
      rw [mul_assoc _ (√(T : ℝ)), mul_div_cancel₀ _ hs]
      gcongr))
  refine main.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hc))
  have c5 : #{r : Fin 11 | r.val < 5} = 5 := by decide
  have c6 : #{r : Fin 11 | ¬r.val < 5} = 6 := by decide
  have p1 : exp (-κ + 9 / 32 * κ * (1 / discount (256 : ℕ) 49 weightStock - 1) + 3 * T * ∑ r, 1 / M.width r ^ 2) ≤
      (∑ i ∈ range 8, k ^ i / i.factorial)⁻¹ := by
    have q1 : 1 / discount (256 : ℕ) 49 weightStock - 1 ≤ 0.06747 := by
      rw [sub_le_iff_le_add, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd)]; linarith
    have q2 : 3 * (T : ℝ) * ∑ r, 1 / M.width r ^ 2 ≤ 0.000002 := by
      have e : ∀ r : Fin 11, 1 / M.width r ^ 2 = if r.val < 5 then 1 / (32 * V * T) else 1 / (V * T) := fun r => by
        rw [hw]; split_ifs <;> rfl
      simp only [e]
      rw [sum_ite, sum_const, sum_const, c5, c6, nsmul_eq_mul, nsmul_eq_mul]
      rw [show 3 * (T : ℝ) * (((5 : ℕ) : ℝ) * (1 / (32 * V * T)) + ((6 : ℕ) : ℝ) * (1 / (V * T))) = 591 / 32 / V by
        push_cast; field_simp; norm_num, div_le_iff₀ hV0]
      nlinarith
    have q3 : 9 / 32 * κ * (1 / discount (256 : ℕ) 49 weightStock - 1) ≤ 9 / 32 * κ * 0.06747 := by gcongr
    refine (exp_le_exp.2 (show _ ≤ -k by linarith)).trans ?_
    rw [exp_neg]
    exact inv_anti₀ (sum_pos' (fun i _ => by positivity) ⟨0, by simp, by simp⟩) (Real.sum_le_exp_of_nonneg hk0 8)
  have p2 : ∑ r, weightStock r ^ 2 * √(27 / 8 * T * M.shiftSq 49 (fun _ => √(20 / 3)) r / weightStock r) ≤
      5 * ((1 / 1000) ^ 2 * a₁) + 6 * ((199 / 1200) ^ 2 * a₂) := by
    refine (sum_le_sum (g := fun r => if r.val < 5 then (1 / 1000) ^ 2 * a₁ else (199 / 1200) ^ 2 * a₂)
      fun r _ => ?_).trans (le_of_eq ?_)
    · rw [hsh, weightStock]
      split_ifs
      · refine mul_le_mul_of_nonneg_left (sqrt_le_iff.2 ⟨ha₁, le_trans (le_of_eq ?_) h₁⟩) (by norm_num)
        field_simp
      · refine mul_le_mul_of_nonneg_left (sqrt_le_iff.2 ⟨ha₂, le_trans (le_of_eq ?_) h₂⟩) (by norm_num)
        field_simp
    · rw [sum_ite, sum_const, sum_const, c5, c6]; simp
  have p3 : exp (0.87 * T * ∑ r, M.shiftSq 49 (fun _ => √(20 / 3)) r) ≤ E := by
    refine le_trans (exp_le_exp.2 (le_trans (le_of_eq ?_) hq)) (exp_small_le hq0 hq1 hE)
    simp only [hsh]
    rw [sum_ite, sum_const, sum_const, c5, c6, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; field_simp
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

theorem atLeast_gaussian {V N v₁ v₂ : ℝ} (hV : 10 ^ 7 ≤ V) (hT : 0 < T) (h₁ : 2 ≤ v₁) (h₂ : 2 ≤ v₂) {ν κ k : ℝ}
    (hν0 : 0 < ν) (hν : (ν ^ 2) ^ 28 ≤ (256 * 49 * (v₁ - 0.7 ^ 2) / (32 * V) / (11 / 140)) ^ 11 *
      (256 * 49 * (v₂ - 0.7 ^ 2) / V / (17 / 168)) ^ 17) (hk0 : 0 ≤ k) (hκ2 : κ ≤ 3 / 2)
    (hκ : κ ≤ level 7.9 * (1 - 0.01743 / 7.9) * 0.98216 * ν)
    (hkκ : k + (1.7 * 256 * 49 * 0.7 ^ 2 + 7) * (197 / 32 / V) + 0.000001 ≤ κ) (hN : 0 < N)
    (hc : N ≤ ((∑ i ∈ range 8, k ^ i / i.factorial) * (1 - 0.007521) ^ 2) ^ T) : AtLeast T V (gaussian v₁ v₂) N := by
  intro D M hrow ht hP hk
  have hx := gain_num
  have hd := drift_num
  have hL := Gauss.level_pos (K := 7.9) (by norm_num)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV
  have c5 : #{r : Fin 11 | r.val < 5} = 5 := by decide
  have c6 : #{r : Fin 11 | ¬r.val < 5} = 6 := by decide
  have c6' : #{r : Fin 11 | 5 ≤ r.val} = 6 := by decide
  have hw : ∀ r, M.width r ^ 2 = if r.val < 5 then 32 * V * T else V * T := fun r => by
    rw [hrow.1]; beta_reduce; split_ifs <;> exact sq_sqrt (by positivity)
  have hC : M.ChallengesOk 49 := fun d => by
    obtain ⟨c, hc, e⟩ := hrow.2.2 d
    simp only [e]
    exact ⟨by simp [row_sq hc], (negacyclic_ok hc).2⟩
  have hs : √(T : ℝ) ≠ 0 := (sqrt_pos.2 hT0).ne'
  set A₁ := 256 * 49 * (v₁ - 0.7 ^ 2) / (32 * V) / (11 / 140) with hA₁
  set A₂ := 256 * 49 * (v₂ - 0.7 ^ 2) / V / (17 / 168) with hA₂
  have p₁ : 0 < A₁ := by have : 0 < v₁ - 0.7 ^ 2 := by norm_num; linarith
                         positivity
  have p₂ : 0 < A₂ := by have : 0 < v₂ - 0.7 ^ 2 := by norm_num; linarith
                         positivity
  let ρ : Fin T → Fin 11 → ℝ := fun _ r => if r.val < 5 then √v₁ else √v₂
  have hf : ∀ j r, ((256 : ℕ) : ℝ) * 49 * (ρ j r ^ 2 - 0.7 ^ 2) / M.width r ^ 2 / weight65 r =
      if r.val < 5 then A₁ / T else A₂ / T := fun j r => by
    rw [hw, weight65]; simp only [ρ]
    split_ifs
    · rw [sq_sqrt (by linarith), hA₁]; push_cast; field_simp
    · rw [sq_sqrt (by linarith), hA₂]; push_cast; field_simp
  have hρ : M.Wide ρ 49 0.7 1.41 weight65 (ν / √T) := fun j => by
    refine ⟨fun r => by rw [hrow.2.1 j]; rfl, fun r => ?_, ?_⟩
    · simp only [ρ]; split_ifs <;> exact le_sqrt_of_sq_le (by norm_num; linarith)
    · simp only [hf]
      refine le_prod65 (fun r => by split_ifs <;> positivity) (by positivity) ?_
      rw [sum_congr rfl (g := fun _ => log (A₁ / T)) fun r hr => by rw [if_pos (mem_filter.1 hr).2],
        sum_congr rfl (g := fun _ => log (A₂ / T)) (s₁ := {r : Fin 11 | 5 ≤ r.val}) fun r hr => by
          rw [if_neg (not_lt.2 (mem_filter.1 hr).2)], sum_const, sum_const, c5, c6', div_pow, sq_sqrt hT0.le,
        log_div (by positivity) hT0.ne', log_div p₁.ne' hT0.ne', log_div p₂.ne' hT0.ne']
      have := log_le_log (by positivity) hν
      rw [log_mul (by positivity) (by positivity), log_pow _ 28, log_pow _ 11, log_pow _ 17] at this
      simp only [nsmul_eq_mul]
      push_cast at this ⊢
      linarith
  have hs' : 0.98216 * √T ≤ √(discount (256 : ℕ) 49 weight65 * T) := by
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_sqrt hT0.le]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) discount65) hT0.le
  have hβ : 1 - 0.01743 / 7.9 ≤ 1 - drift ((11 : ℕ) * (256 : ℕ)) 0.7 1.41 / 7.9 := by gcongr
  have he : M.extra 49 0.7 ≤ (1.7 * 256 * 49 * 0.7 ^ 2 + 7) * (197 / 32 / V) + 0.000001 := by
    have e : ∀ r : Fin 11, 1 / M.width r ^ 2 = if r.val < 5 then 1 / (32 * V * T) else 1 / (V * T) := fun r => by
      rw [hw]; split_ifs <;> rfl
    rw [Model.extra]
    simp only [e]
    rw [sum_ite, sum_const, sum_const, c5, c6, nsmul_eq_mul, nsmul_eq_mul]
    refine add_le_add (le_of_eq ?_) (by norm_num)
    push_cast; field_simp; norm_num
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hkκ
  have main := lowerBound_holds T 11 256 D M ρ 49 0.7 1.41 (1 / 2 ^ 64) (ν / √T) 7.9 κ weight65 ht hP (by norm_num)
    hC weights65 (by norm_num) hρ (by norm_num) hk (by norm_num) (by norm_num)
    (fun r => by rw [hw]; split_ifs <;> nlinarith) (by linarith) (by linarith) hκ0 hκ2
    (hκ.trans (by
      have : (0 : ℝ) ≤ 1 - 0.01743 / 7.9 := by norm_num
      have h2 := this.trans hβ
      calc _ = level 7.9 * (1 - 0.01743 / 7.9) * (0.98216 * √T) * (ν / √T) := by field_simp
        _ ≤ level 7.9 * (1 - 0.01743 / 7.9) * √(discount (256 : ℕ) 49 weight65 * T) * (ν / √T) := by gcongr
        _ ≤ _ := by gcongr))
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 < 1 - Discrete.gain (1 / 2 ^ 64) 7.9 ((11 : ℕ) * (256 : ℕ)) 0.7 := by linarith
  have h2 : exp (M.extra 49 0.7 - κ) ≤ exp (-k) := exp_le_exp.2 (by linarith)
  refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h2 (by positivity)) T).trans ?_
  rw [exp_neg, ← one_div, div_div, div_pow, one_pow]
  refine one_div_le_one_div_of_le hN (hc.trans (pow_le_pow_left₀ (by positivity) ?_ T))
  gcongr
  exact Real.sum_le_exp_of_nonneg hk0 8

theorem noTestBelow_holds : NoTestBelow := by
  refine ⟨⟨atLeast ?_ ?_ (ν := 0.04777) (κ := 0.25955) (k := 0.25462) (a₁ := 0.199) (a₂ := 0.08741) (q := 0.002011)
      (E := 1.002014) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    atLeast ?_ ?_ (ν := 0.05616) (κ := 0.30514) (k := 0.29934) (a₁ := 0.234) (a₂ := 0.10276) (q := 0.002779)
      (E := 1.002783) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    atLeast ?_ ?_ (ν := 0.068869) (κ := 0.37419) (k := 0.36708) (a₁ := 0.2869) (a₂ := 0.12601) (q := 0.004179)
      (E := 1.004188) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    atLeast ?_ ?_ (ν := 0.078362) (κ := 0.42577) (k := 0.41768) (a₁ := 0.3264) (a₂ := 0.14338) (q := 0.00541)
      (E := 1.005425) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    atLeast_gaussian ?_ ?_ ?_ ?_ (ν := 0.039229) (κ := 0.30841) (k := 0.30798) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    atLeast_gaussian ?_ ?_ ?_ ?_ (ν := 0.048801) (κ := 0.38366) (k := 0.38302) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  norm_num [sum_range_succ, Nat.factorial, level]

end LowerBounds.Reject.Placed
