import QuantumRewinding.CompiledArgument
/-! The parameters of Fill and its number of calls. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem pow43 (c : ℕ) (h : 18 ≤ c) : (2 * c + 2 : ℝ) ≤ (4 / 3) ^ c := by
  induction c, h using Nat.le_induction with
  | base => norm_num
  | succ c hc ih =>
    have : (18 : ℝ) ≤ c := by exact_mod_cast hc
    rw [pow_succ]; push_cast; linarith
/-- Parameters with n a power of two and J(n + 2C) ≤ (160 + 132ν)J²N/ζ calls. -/
theorem gPar_calls {ν ζ t : ℝ} (hν : 0 ≤ ν) (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) (t1 : 1 ≤ t) {J : ℕ}
    (hJ : J = ⌈Real.logb (5 / 4) (2 * t / ζ)⌉₊) : ∃ C, ∀ N t', 1 ≤ t' → t' ≤ t → t' ≤ N → ∃ e, GPar ν ζ N t' J (2 ^ e) C ∧
      (J * (2 ^ e + 2 * C) : ℝ) ≤ (160 + 132 * ν) * J ^ 2 * N / ζ := by
  have a : 2 ≤ 2 * t / ζ := by rw [le_div_iff₀ ζ0]; linarith
  have ep : 2 * t / ζ ≤ (5 / 4) ^ J := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) (by linarith), hJ]; exact Nat.le_ceil _
  have J4 : 4 ≤ J := by
    by_contra c
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 5 / 4 by norm_num) (show J ≤ 3 by omega)
    linarith [show ((5 / 4 : ℝ)) ^ 3 < 2 by norm_num]
  have J4' : (4 : ℝ) ≤ J := by exact_mod_cast J4
  have y4 : 4 ≤ J / ζ := by rw [le_div_iff₀ ζ0]; linarith
  have f1 := Nat.floor_le (show 0 ≤ 9 * (J / ζ) / 2 by linarith)
  have f2 := Nat.lt_floor_add_one (9 * (J / ζ) / 2)
  have p := pow43 ⌊9 * (J / ζ) / 2⌋₊ (Nat.le_floor (by push_cast; linarith))
  refine ⟨⌊9 * (J / ζ) / 2⌋₊, fun N t' t1' tt tN => ?_⟩
  have yN : J / ζ ≤ J / ζ * N := le_mul_of_one_le_right (by linarith) (by linarith)
  have νN := mul_nonneg hν (show 0 ≤ J / ζ * N by linarith)
  have e1 : 66 * (ν + 8 / 7) * J * N / ζ = 66 * (ν * (J / ζ * N)) + 528 / 7 * (J / ζ * N) := by ring
  obtain ⟨e, l, u⟩ := exists_nat_pow_near (x := 66 * (ν + 8 / 7) * J * N / ζ) (y := 2) (by rw [e1]; linarith) one_lt_two
  refine ⟨e + 1, ⟨hν, ζ0, ζ1, t1', tN, le_trans (by gcongr) ep, by push_cast; exact u.le, ?_⟩, ?_⟩
  · rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, inv_pow, show ζ / (9 * J) = (9 * (J / ζ))⁻¹ by field_simp]
    exact inv_anti₀ (by linarith) (by linarith)
  · rw [show (160 + 132 * ν) * J ^ 2 * N / ζ = J * (160 * (J / ζ * N) + 132 * (ν * (J / ζ * N))) by ring, pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem GPar.four {ν ζ N t : ℝ} {J n C : ℕ} (p : GPar ν ζ N t J n C) : (4 : ℝ) ≤ J := by
  have a : 2 ≤ 2 * t / ζ := by rw [le_div_iff₀ p.ζ0]; linarith [p.t1, p.ζ1]
  have : 4 ≤ J := by
    by_contra c
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 5 / 4 by norm_num) (show J ≤ 3 by omega)
    linarith [show ((5 / 4 : ℝ)) ^ 3 < 2 by norm_num, p.epochs]
  exact_mod_cast this
theorem game_runs {J r ζ l L : ℝ} (J4 : 4 ≤ J) (r1 : 1 ≤ r) (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) (l1 : 1 ≤ l) (lL : l ≤ L) :
    2 + 320 * J ^ 2 * r * L / ζ + 4 * (1 + 63 * (3 / 2) * J * l / (ζ / r)) ≤ 420 * J ^ 2 * r * L / ζ := by
  have a : 1 ≤ r / ζ := by rw [le_div_iff₀ ζ0]; linarith
  have b : 1 ≤ r / ζ * l := one_le_mul_of_one_le_of_one_le a l1
  have c : r / ζ * l ≤ r / ζ * L := mul_le_mul_of_nonneg_left lL (by linarith)
  rw [show 320 * J ^ 2 * r * L / ζ = 320 * (J * (J * (r / ζ * L))) by ring,
    show 420 * J ^ 2 * r * L / ζ = 420 * (J * (J * (r / ζ * L))) by ring,
    show 63 * (3 / 2) * J * l / (ζ / r) = 63 * (3 / 2) * (J * (r / ζ * l)) by field_simp]
  have d := mul_le_mul_of_nonneg_left c (show 0 ≤ J by linarith)
  have e := mul_le_mul J4 b zero_le_one (by linarith)
  have f := mul_le_mul_of_nonneg_right J4 (show 0 ≤ J * (r / ζ * L) by linarith)
  linarith

end QuantumRewinding
