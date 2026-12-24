import LowerBounds.Rounds.Proof.OneOracleTools
import LowerBounds.Rounds.Proof.Level
/-! # The arithmetic of one round on one oracle

From the birthday bound less small losses to a cost of at most $4.02\,\Gamma$, and from there to the levels. The losses
are a share $2^{-119}$ of tables, and a term at most the forger's calls over $2^{218}$. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

set_option exponentiation.threshold 600 in
theorem loss_small {g units x y z : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ 2 ^ 201) (hu : 2 ^ 112 ≤ units) (hx : x ≤ 1 / 2 ^ 119)
    (hy : y ≤ units / 2 ^ 218) (hz : z ≤ 1 / 2 ^ 107 + units / 2 ^ 300) : 4 * g * (x + y + z) ≤ units / 1000 := by
  rcases le_or_gt 0 (x + y + z) with hpos | hneg
  · have h1 : 4 * g * (x + y + z) ≤ 4 * 2 ^ 201 * (1 / 2 ^ 119 + units / 2 ^ 218 + (1 / 2 ^ 107 + units / 2 ^ 300)) := by
      have : x + y + z ≤ 1 / 2 ^ 119 + units / 2 ^ 218 + (1 / 2 ^ 107 + units / 2 ^ 300) := by linarith
      exact mul_le_mul (by linarith) this hpos (by norm_num)
    have h2 : (4 : ℝ) * 2 ^ 201 * (1 / 2 ^ 119 + units / 2 ^ 218 + (1 / 2 ^ 107 + units / 2 ^ 300)) =
        2 ^ 84 + 2 ^ 96 + units * (1 / 2 ^ 15 + 1 / 2 ^ 97) := by ring
    have h3 : (2 : ℝ) ^ 84 + 2 ^ 96 ≤ units * (1 / 2 ^ 12) := by nlinarith
    have h4 : units * (1 / 2 ^ 12) + units * (1 / 2 ^ 15 + 1 / 2 ^ 97) ≤ units / 1000 := by nlinarith
    linarith
  · have : 4 * g * (x + y + z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
    have : (0 : ℝ) ≤ units / 1000 := by positivity
    linarith

theorem final_step {units g Γ s d : ℝ} (hg : g = Γ / 0.999) (hΓ0 : 0 ≤ Γ) (hcost : units ≤ 4 * g * (s + d))
    (hl : 4 * g * d ≤ units / 1000) (hu : 0 < units) : units ≤ 4.02 * Γ * s := by
  have h1 : units * (999 / 1000) ≤ 4 * g * s := by nlinarith
  have hs : 0 ≤ s := by
    by_contra h
    have : 4 * g * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by rw [hg]; positivity) (le_of_lt (not_le.1 h))
    nlinarith
  rw [hg] at h1
  have h2 : 4 * (Γ / 0.999) * s = (4 / 0.999) * Γ * s := by ring
  have h3 : (4 / 0.999) * Γ * s ≤ 4.02 * 0.999 * Γ * s := by
    have : (4 / 0.999 : ℝ) ≤ 4.02 * 0.999 := by norm_num
    have : 0 ≤ Γ * s := mul_nonneg hΓ0 hs
    nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 600 in
/-- **Cost with losses.** -/
theorem one_arith_of {K q P Q B : ℕ} {e s p δ L₁ : ℝ} (h225 : (2 : ℝ) ^ 225 ≤ B) (hK : 0 < K) (hKq : K ≤ q)
    (hP : 1 ≤ P) (hQ : (Q : ℝ) ≤ 2 ^ 90) (hp : 0 < p) (he : p ≤ e) (he1 : e ≤ 1)
    (hΓ : √(K * q * P * B : ℝ) / p ≤ 2 ^ 200) (hδ : δ ≤ 1 / 2 ^ 119)
    (hL : L₁ ≤ (2 * Q + requests K q P B * q + targets K q P B : ℝ) / 2 ^ 218)
    (hs : birthdayBound K q P B (2 ^ 512) Q (requests K q P B) (targets K q P B) e - δ - L₁ ≤ s) :
    2 ^ 112 ≤ (2 * Q + requests K q P B * q + targets K q P B : ℝ) ∧
      (2 * Q + requests K q P B * q + targets K q P B : ℝ) ≤ 4.02 * (√(K * q * P * B : ℝ) / p) * s := by
  set m := requests K q P B with hmdef
  set n := targets K q P B with hndef
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hKL' : (K : ℝ) ≤ q := by exact_mod_cast hKq
  have hq0 : (0 : ℝ) < q := by linarith
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hBr : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) h225
  have hKLp : (0 : ℝ) < K * q := mul_pos hK0 hq0
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = √(P * B / (K * q) : ℝ) := ⟨_, rfl⟩
  have h0 : 0 < m₀ := hm₀ ▸ Real.sqrt_pos.2 (by positivity)
  have hsq : m₀ ^ 2 * (K * q) = P * B := by
    rw [hm₀, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hKLp.ne']
  have hG : √(K * q * P * B : ℝ) = m₀ * K * q := by
    rw [show (K * q * P * B : ℝ) = (m₀ * K * q) ^ 2 by linear_combination (-(K * q : ℝ)) * hsq,
      Real.sqrt_sq (by positivity)]
  rw [hG] at hΓ ⊢
  have h1 : m₀ ≤ m := hm₀ ▸ Nat.le_ceil _
  have h2 : (m : ℝ) < m₀ + 1 := hm₀ ▸ Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hmr := h0.trans_le h1
  have hp1 := he.trans he1
  -- sizes
  have hW : 2 ^ 112 ≤ m₀ * q := by
    refine le_of_sq (by positivity) (by positivity) ?_
    have a : m₀ ^ 2 * (K * q) ≤ m₀ ^ 2 * (q * q) := by gcongr
    have b : 1 * (B : ℝ) ≤ P * B := by gcongr
    calc ((2 : ℝ) ^ 112) ^ 2 ≤ 2 ^ 225 := by norm_num
      _ ≤ (m₀ * q) ^ 2 := by nlinarith
  have hΓp : m₀ * K * q ≤ 2 ^ 200 * p := by rw [div_le_iff₀ hp] at hΓ; exact hΓ
  have hplo : 1 / 2 ^ 88 ≤ p := by
    have : (2 : ℝ) ^ 112 ≤ 2 ^ 200 * p := by nlinarith
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hm0 : m₀ ≤ 2 ^ 200 := by
    have : m₀ * 1 ≤ m₀ * (K * q) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hKr (by linarith)) h0.le
    nlinarith
  have hn1 : (n : ℝ) < m₀ * q + 1 := by
    have e1 : P * B / (m * K) ≤ m₀ * q := by
      rw [div_le_iff₀ (by positivity), ← hsq]
      calc m₀ ^ 2 * (K * q) = m₀ * q * (m₀ * K) := by ring
        _ ≤ m₀ * q * (m * K) := by gcongr
    have : (n : ℝ) < P * B / (m * K) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hnm : (n : ℝ) ≤ 2 ^ 200 + 1 := by
    have : m₀ * q ≤ 2 ^ 200 := by nlinarith
    linarith
  have hm1 : (m : ℝ) ≤ 2 ^ 200 + 1 := by linarith
  set units : ℝ := 2 * Q + m * q + n with hu
  have hmq : m₀ * q ≤ m * q := mul_le_mul_of_nonneg_right h1 hq0.le
  have hunits : 2 ^ 112 ≤ units := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  -- the rate
  have hx : m₀ * K * q ≤ 0.3 * B * (0.999 * p) := by
    have : (2 : ℝ) ^ 200 ≤ 0.3 * 2 ^ 225 * 0.999 := by norm_num
    nlinarith
  have h13 := round_le hP1 hBr (by linarith : 0.999 * p ≤ 1) h0 hsq hx h2
  have hξ := rate_le (θ := 1 / 1000) hK0 hBr h0 (le_refl _) hsq hmr h13 (by linarith [show (1000 : ℝ) ≤ 2 ^ 112 by norm_num])
  have hα0 : (0 : ℝ) ≤ 1 - m * K * ((1 + 1 / 1000) / B) / P := by rw [sub_nonneg, div_le_one (by linarith)]; exact hξ
  have hα1 : (1 : ℝ) - m * K * ((1 + 1 / 1000) / B) / P ≤ 1 := sub_le_self _ (by positivity)
  set c : ℝ := (1 - 1 / 1000) / B / ((1 + 1 / 1000) / B) * (1 - (1 - m * K * ((1 + 1 / 1000) / B) / P) ^ n) with hc
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_one₀ hα0 hα1))
  set o : ℝ := (m - 1) * K * q * ((1 + 1 / 1000) / B) / 2 with ho
  set T : ℝ := (m + n) * (m + n + Q + m * q) / 2 ^ 512 with hT
  have hbB : birthdayBound K q P B (2 ^ 512) Q m n e = c * (e - (m + n + 1) * Q / 2 ^ 512 - o) / K - T := by
    simp only [birthdayBound, hc, ho, hT]
  -- the chance term
  have hsmall : (m + n + 1) * Q / 2 ^ 512 ≤ 0.001 * p := by
    have h3 : ((m : ℝ) + n + 1) * Q ≤ (2 ^ 200 + 1 + (2 ^ 200 + 1) + 1) * 2 ^ 90 :=
      mul_le_mul (by linarith) hQ hQ0 (by positivity)
    have h4 : ((m : ℝ) + n + 1) * Q / 2 ^ 512 ≤ (2 ^ 200 + 1 + (2 ^ 200 + 1) + 1) * 2 ^ 90 / 2 ^ 512 :=
      div_le_div_of_nonneg_right h3 (by positivity)
    have h5 : ((2 : ℝ) ^ 200 + 1 + (2 ^ 200 + 1) + 1) * 2 ^ 90 / 2 ^ 512 ≤ 0.001 * (1 / 2 ^ 88) := by norm_num
    linarith
  have hs' : c * (0.999 * p - o) / K ≤ s + δ + L₁ + T := by
    have a : c * (0.999 * p - o) / K ≤ c * (e - (m + n + 1) * Q / 2 ^ 512 - o) / K := by
      gcongr; linarith
    rw [hbB] at hs
    linarith
  have cost := cost_arith (K := K) (L := q) (P := P) (B := B) (p := 0.999 * p) (θ := 1 / 1000) (Q := 2 * Q)
    (m₀ := m₀) (m := m) (n := n) (s := s + δ + L₁ + T) hK0 hq0 hP1 hBr (by positivity) (by linarith) (by norm_num)
    le_rfl (by positivity) h0 hsq h1 h2 (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity)) hx
    (by linarith [show (1000 : ℝ) * (2 * 2 ^ 90 + 1) ≤ 2 ^ 112 by norm_num]) hs'
  refine ⟨hunits, ?_⟩
  -- the losses, against the calls
  have hTle : T ≤ 1 / 2 ^ 107 + units / 2 ^ 300 := by
    have a : ((m : ℝ) + n) ≤ 2 ^ 202 := by linarith [show (2 : ℝ) ^ 200 + 1 + (2 ^ 200 + 1) ≤ 2 ^ 202 by norm_num]
    have b : ((m : ℝ) + n + Q + m * q) ≤ 2 ^ 203 + units := by linarith
    have c1 : T ≤ 2 ^ 202 * (2 ^ 203 + units) / 2 ^ 512 := by
      rw [hT]
      exact div_le_div_of_nonneg_right (mul_le_mul a b (by positivity) (by positivity)) (by positivity)
    have c2 : (2 : ℝ) ^ 202 * (2 ^ 203 + units) / 2 ^ 512 = 2 ^ 405 / 2 ^ 512 + units / 2 ^ 310 := by ring
    have c3 : (2 : ℝ) ^ 405 / 2 ^ 512 ≤ 1 / 2 ^ 107 := by norm_num
    have c4 : units / 2 ^ 310 ≤ units / 2 ^ 300 := div_le_div_of_nonneg_left (by linarith) (by positivity) (by norm_num)
    linarith
  have g : m₀ * K * q / (0.999 * p) ≤ 2 ^ 201 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hloss := loss_small (by positivity) g hunits hδ hL hTle
  exact final_step (g := m₀ * K * q / (0.999 * p)) (by field_simp) (by positivity) (le_of_le_of_eq cost (by ring))
    hloss (by linarith)

end LowerBounds.Rounds
