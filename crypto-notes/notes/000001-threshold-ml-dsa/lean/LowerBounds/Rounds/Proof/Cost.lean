import LowerBounds.Rounds.Proof.Birthday
/-! The cost of the balanced search. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

section Arithmetic
variable {K L P B p θ Q m₀ m : ℝ}

/-- The calls of the balanced search are at most 2.07 times `m₀ L`, and one more. -/
theorem calls_le {m' : ℝ} (hL : 0 < L) (h0 : 0 < m₀) (h1 : m₀ ≤ m) (h2 : m ≤ 1.3 * m₀)
    (h3 : m' ≤ m₀ ^ 2 * L / m + 1) : m * L + m' ≤ 2.07 * (m₀ * L) + 1 := by
  have hm : 0 < m := h0.trans_le h1
  have : m₀ ^ 2 / m ≤ 2.07 * m₀ - m := by
    rw [div_le_iff₀ hm]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg h0.le (sub_nonneg.2 h2)]
  have h4 : m₀ ^ 2 * L / m = m₀ ^ 2 / m * L := by ring
  nlinarith [mul_le_mul_of_nonneg_right this hL.le]

/-- Rounding the number of requests up adds at most three tenths. -/
theorem round_le (hP : 1 ≤ P) (hB : 0 < B) (hp : p ≤ 1) (h0 : 0 < m₀) (hsq : m₀ ^ 2 * (K * L) = P * B)
    (hx : m₀ * K * L ≤ 0.3 * B * p) (h2 : m < m₀ + 1) : m ≤ 1.3 * m₀ := by
  have a : B ≤ m₀ * (m₀ * K * L) := by nlinarith
  have b : m₀ * (m₀ * K * L) ≤ m₀ * (0.3 * B) := mul_le_mul_of_nonneg_left (by nlinarith) h0.le
  have c : 1 ≤ 0.3 * m₀ := by
    by_contra hc
    nlinarith [mul_pos hB (sub_pos.2 (not_le.1 hc))]
  linarith

theorem rate_le (hK : 0 < K) (hB : 0 < B) (h0 : 0 < m₀) (hθ : θ ≤ 1 / 1000) (hsq : m₀ ^ 2 * (K * L) = P * B)
    (hm : 0 < m) (h2 : m ≤ 1.3 * m₀) (hW : 1000 ≤ m₀ * L) : m * K * ((1 + θ) / B) ≤ P := by
  rw [← mul_div_assoc, div_le_iff₀ hB, ← hsq]
  have a : m * (1 + θ) ≤ m₀ * (m₀ * L) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right a hK.le]

/-- One match on average gives a match with chance at least $1 - 1/e$. -/
theorem match_ge {ξ : ℝ} {n : ℕ} (h1 : ξ ≤ 1) (h : 1 ≤ ξ * n) : 0.632 ≤ 1 - (1 - ξ) ^ n := by
  have a : (1 - ξ) ^ n ≤ Real.exp (-ξ) ^ n :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-ξ)]) _
  rw [← Real.exp_nat_mul] at a
  have c : Real.exp (n * -ξ) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  linarith [Real.exp_neg_one_lt_d9]

theorem overlap_small (hK : 0 < K) (hL : 0 < L) (hB : 0 < B) (hp : 0 < p) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 1000)
    (hx : m₀ * K * L ≤ 0.3 * B * p) (h2 : m < m₀ + 1) : 0.849 * p ≤ p - (m - 1) * K * L * ((1 + θ) / B) / 2 := by
  have a : (m - 1) * K * L ≤ 0.3 * B * p := by nlinarith [mul_pos hK hL]
  have b : (m - 1) * K * L * ((1 + θ) / B) ≤ 0.3 * B * p * ((1 + θ) / B) :=
    mul_le_mul_of_nonneg_right a (by positivity)
  have c : 0.3 * B * p * ((1 + θ) / B) = 0.3 * p * (1 + θ) := by field_simp
  nlinarith

theorem cost_arith {s : ℝ} {n : ℕ} (hK : 0 < K) (hL : 0 < L) (hP : 1 ≤ P) (hB : 0 < B) (hp : 0 < p) (hp1 : p ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 1000) (hQ0 : 0 ≤ Q) (h0 : 0 < m₀) (hsq : m₀ ^ 2 * (K * L) = P * B) (h1 : m₀ ≤ m)
    (h2 : m < m₀ + 1) (h3 : P * B / (m * K) ≤ n) (h4 : n < P * B / (m * K) + 1) (hx : m₀ * K * L ≤ 0.3 * B * p)
    (hW : 1000 * (Q + 1) ≤ m₀ * L)
    (hs : (1 - θ) / B / ((1 + θ) / B) * (1 - (1 - m * K * ((1 + θ) / B) / P) ^ n) *
      (p - (m - 1) * K * L * ((1 + θ) / B) / 2) / K ≤ s) : Q + m * L + n ≤ 4 * (m₀ * K * L / p) * s := by
  have hm : 0 < m := h0.trans_le h1
  have h13 := round_le hP hB hp1 h0 hsq hx h2
  have hcalls := calls_le (m' := n) hL h0 h1 h13 (by
    have : P * B / (m * K) = m₀ ^ 2 * L / m := by rw [← hsq]; field_simp
    linarith)
  have f1 : (0.998 : ℝ) ≤ (1 - θ) / B / ((1 + θ) / B) := by
    rw [div_div_div_cancel_right₀ hB.ne', le_div_iff₀ (by linarith)]; linarith
  have f2 : (0.632 : ℝ) ≤ 1 - (1 - m * K * ((1 + θ) / B) / P) ^ n := by
    refine match_ge ((div_le_one (by linarith)).2 (rate_le hK hB h0 hθ hsq hm h13 (by linarith))) ?_
    have e : m * K * ((1 + θ) / B) / P * (P * B / (m * K)) = 1 + θ := by field_simp
    have : 0 ≤ m * K * ((1 + θ) / B) / P := by positivity
    linarith [mul_le_mul_of_nonneg_left h3 this]
  have f3 := overlap_small hK hL hB hp hθ0 hθ hx h2
  have f4 : 0.998 * 0.632 * (0.849 * p) / K ≤ s := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hK.le) hs
    exact mul_le_mul (mul_le_mul f1 f2 (by norm_num) (by linarith)) f3 (by positivity)
      (mul_nonneg (by linarith) (by linarith))
  calc Q + m * L + n ≤ 4 * (m₀ * K * L / p) * (0.998 * 0.632 * (0.849 * p) / K) := by
        have : 4 * (m₀ * K * L / p) * (0.998 * 0.632 * (0.849 * p) / K) = 4 * 0.998 * 0.632 * 0.849 * (m₀ * L) := by
          field_simp
        rw [this]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left f4 (by positivity)
end Arithmetic

theorem ends_le_one {Ω V M W Y C Z Cl : Type} [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y]
    {S : Scheme Ω V M W Y C Z} {K L : ℕ} (Λ : Lister S K L) (T : Convert V W C Z Cl) (μ : M) : ends Λ T μ ≤ 1 := by
  rw [ends, pr_eq]; exact avg_le fun _ => ind_le_one

theorem cost_proof : Cost := by
  intro Ω V M W Y C Z Cl _ _ _ _ _ _ _ _ S K L B Q Λ T θ p P m m' μ μ' hinj hθ0 hθ hB hK hL hp hsum hx hQ
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast Fintype.card_pos
  have hBr : (0 : ℝ) < B := by
    rcases (Nat.cast_nonneg (α := ℝ) B).eq_or_lt with h | h
    · rw [← h, mul_zero, Real.sqrt_zero] at hQ
      have : (0 : ℝ) < 1000 * (Q + 1) * K := by positivity
      linarith
    · exact h
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = √(P * B / (K * L) : ℝ) := ⟨_, rfl⟩
  have h0 : 0 < m₀ := hm₀ ▸ Real.sqrt_pos.2 (by positivity)
  have hsq : m₀ ^ 2 * (K * L) = P * B := by rw [hm₀, Real.sq_sqrt (by positivity)]; field_simp
  have hΓ : √(K * L * P * B : ℝ) = m₀ * K * L := by
    rw [show (K * L * P * B : ℝ) = (m₀ * K * L) ^ 2 by linear_combination (-(K * L : ℝ)) * hsq,
      Real.sqrt_sq (by positivity)]
  rw [hΓ] at hx hQ ⊢
  have h1 : m₀ ≤ m := hm₀ ▸ Nat.le_ceil _
  have h2 : (m : ℝ) < m₀ + 1 := hm₀ ▸ Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hmr : (0 : ℝ) < m := h0.trans_le h1
  have hp1 : p ≤ 1 := by
    have : ∑ i, ends Λ T (μ i) ≤ ∑ _i : Fin m, (1 : ℝ) := sum_le_sum fun i _ => ends_le_one Λ T _
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact le_of_mul_le_mul_left (hsum.trans this) hmr
  rw [div_le_iff₀ hp] at hx
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hW : 1000 * (Q + 1) ≤ m₀ * L := le_of_mul_le_mul_right (by linarith) hKr
  have hξ := rate_le hKr hBr h0 hθ hsq hmr (round_le hP1 hBr hp1 h0 hsq hx h2) (by linarith)
  exact cost_arith hKr hLr hP1 hBr hp hp1 hθ0 hθ hQ0 h0 hsq h1 h2 (Nat.le_ceil _)
    (Nat.ceil_lt_add_one (by positivity)) hx hW
    (birthday_proof Ω V M W Y C Z Cl S K L m m' Λ T μ μ' _ _ p hinj (div_nonneg (by linarith) hBr.le) hB hK
      (by exact_mod_cast hmr) hξ hsum).2

end LowerBounds.Rounds
