import LowerBounds.FewVectors.Proof.Vectors
/-! # The factor on one or two vectors -/
noncomputable section
namespace LowerBounds.FewVectors
open Finset Module

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {N T m d : ℕ}

/-- If the count fails at `c = m/F₀`, the factor is at least `F₀`. -/
theorem factor_ge (s : Sharing 𝕜 E N T) (hT : 1 ≤ T) (hN : T ≤ N) (hm : m = N - T + 1) (h0 : 0 < s.hidden)
    (hd : ∀ h, finrank 𝕜 (s.span h) ≤ d) {F ε : ℝ} (hε : 0 < ε) (h : N * d + ε * (N * d - m + 1) < room N m 1 (m / F) ε) :
    F ≤ s.factor := by
  obtain ⟨h1, -, h2⟩ := vectors_holds 𝕜 E N T m s hT hN hm h0
  by_contra hn
  have hF : 0 < s.factor := one_pos.trans_le h1
  exact (h.trans_le ((room_mono hε (div_le_div_of_nonneg_left (Nat.cast_nonneg m) hF (not_le.1 hn).le)
    (div_le_self (Nat.cast_nonneg m) h1)).trans ((h2 d hd).2 ε hε))).false

/-- A lower value of the count from a rational root. -/
theorem room_ge {N q a b : ℕ} {c ε ρ Z : ℝ} (hε : 0 < ε) (hb : b ≠ 0) (hc : c / q = a / b) (hρ : 0 ≤ ρ)
    (h1 : ρ ^ b ≤ ((ε + q) / ε) ^ a) (h2 : 0 ≤ ladder N q c) (h3 : Z < ε * ρ * ladder N q c) : Z < room N q 1 c ε := by
  have e : 1 * ε ^ (1 - c / q) * (ε + q) ^ (c / q) = ε * ((ε + q) / ε) ^ (c / q) := by
    rw [Real.div_rpow (by positivity) hε.le, Real.rpow_sub hε, Real.rpow_one]
    ring
  rw [room, e, hc]
  refine h3.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hε.le) h2)
  rw [div_eq_mul_inv (a : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
  exact (Real.le_rpow_inv_iff_of_pos hρ (by positivity) (by positivity)).2 (by rwa [Real.rpow_natCast])

theorem cells_holds : ClaimCells := by
  intro 𝕜 E _ _ _ _
  refine ⟨fun s h0 => ⟨fun hd => ?_, fun hd => ?_⟩, fun s h0 hd => ?_⟩
  · refine factor_ge (m := 9) (ε := 17 / 2) s (by norm_num) (by norm_num) rfl h0 hd (by norm_num)
      (room_ge (a := 2) (b := 7) (ρ := 1.229) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_) <;>
      simp only [ladder, prod_range_succ, prod_range_zero] <;> norm_num
  · refine factor_ge (m := 9) (ε := 17 / 5) s (by norm_num) (by norm_num) rfl h0 hd (by norm_num)
      (room_ge (a := 5) (b := 14) (ρ := 1.587) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_) <;>
      simp only [ladder, prod_range_succ, prod_range_zero] <;> norm_num
  · refine factor_ge (m := 34) (ε := 20) s (by norm_num) (by norm_num) rfl h0 hd (by norm_num)
      (room_ge (a := 1) (b := 9) (ρ := 1.116) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_) <;>
      simp only [ladder, prod_range_succ, prod_range_zero] <;> norm_num

end LowerBounds.FewVectors
