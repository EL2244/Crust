import Mathlib
noncomputable section
namespace Rime.Lemmas.OneRound.Mark.Node
open Classical Finset Polynomial

theorem root_sum {ω : ℂ} {n : ℕ} (hω : IsPrimitiveRoot ω n) (e : ℕ) :
    ∑ j ∈ range n, (ω ^ j) ^ e = if n ∣ e then (n : ℂ) else 0 := by
  rw [sum_congr rfl fun j _ => pow_right_comm ω j e]
  split
  · next h => simp [(hω.pow_eq_one_iff_dvd e).2 h]
  · next h =>
    rw [geom_sum_eq (mt (hω.pow_eq_one_iff_dvd e).1 h), ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one]
    simp
theorem root_filter {ω : ℂ} {n : ℕ} (hω : IsPrimitiveRoot ω n) (p : ℂ[X]) (m : ℕ) :
    ∑ j ∈ range n, (ω ^ j) ^ m * p.eval (ω ^ j) =
      ∑ i ∈ range (p.natDegree + 1), if n ∣ m + i then n * p.coeff i else 0 := by
  simp only [eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have : ∀ j, (ω ^ j) ^ m * (p.coeff i * (ω ^ j) ^ i) = (ω ^ j) ^ (m + i) * p.coeff i := fun j => by ring
  simp only [this, ← sum_mul, root_sum hω, ite_mul, zero_mul]
def phi (ρ : ℝ) (ζ : ℂ) : ℂ := -ρ * (1 - ζ) ^ 2 / (4 * ζ)
theorem phi_exp (ρ u : ℝ) : phi ρ (Complex.exp (u * Complex.I) ^ 2) = (ρ * Real.sin u ^ 2 : ℝ) := by
  have w0 := Complex.exp_ne_zero (u * Complex.I)
  rw [phi, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sin, Complex.sin, neg_mul (u : ℂ), Complex.exp_neg]
  generalize Complex.exp (u * Complex.I) = w at w0 ⊢
  field_simp
  linear_combination (-4 * ρ * (1 - w ^ 2) ^ 2) * Complex.I_sq
theorem phi_mem {ρ : ℝ} (hρ : 0 < ρ) {ζ : ℂ} (h : ‖ζ‖ = 11 ∨ ‖ζ‖ = 1 / 11) :
    25 * ρ / 11 ≤ ‖phi ρ ζ‖ ∧ ‖phi ρ ζ‖ ≤ 36 * ρ / 11 := by
  have e : ‖phi ρ ζ‖ = ρ * ‖1 - ζ‖ ^ 2 / (4 * ‖ζ‖) := by simp [phi, abs_of_pos hρ]
  have a : ‖1 - ζ‖ ≤ 1 + ‖ζ‖ := by simpa using norm_sub_le 1 ζ
  have b : 1 - ‖ζ‖ ≤ ‖1 - ζ‖ := by simpa using norm_sub_norm_le 1 ζ
  have c : ‖ζ‖ - 1 ≤ ‖1 - ζ‖ := by simpa [norm_sub_rev ζ] using norm_sub_norm_le ζ 1
  rw [e]
  generalize ‖1 - ζ‖ = y at a b c
  rcases h with h | h <;> rw [h] at a b c ⊢
  · have l : 100 ≤ y ^ 2 := by nlinarith
    have u : y ^ 2 ≤ 144 := by nlinarith
    constructor <;> nlinarith
  · have l : 100 / 121 ≤ y ^ 2 := by nlinarith
    have u : y ^ 2 ≤ 144 / 121 := by nlinarith
    have r : ρ * y ^ 2 / (4 * (1 / 11)) = ρ * y ^ 2 * (11 / 4) := by ring
    rw [r]
    constructor <;> nlinarith
theorem exp_div_le {c t b : ℝ} (ht : 0 < t) (h1 : 1 ≤ c * t) (hb : t ≤ b) : Real.exp (c * t) / t ≤ Real.exp (c * b) / b := by
  have e : Real.exp (c * b) = Real.exp (c * t) * Real.exp (c * (b - t)) := by rw [← Real.exp_add]; ring_nf
  have l := Real.add_one_le_exp (c * (b - t))
  have p := Real.exp_pos (c * t)
  rw [div_le_div_iff₀ ht (ht.trans_le hb), e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ p.le
  nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hb), mul_le_mul_of_nonneg_right l ht.le]
def spread (G : ℂ[X]) (ρ : ℝ) : ℂ[X] := ∑ k ∈ range (G.natDegree + 1),
  C (G.coeff k * (-ρ / 4) ^ k) * ((1 - X) ^ (2 * k) * X ^ (G.natDegree - k))
theorem eval_spread (G : ℂ[X]) (ρ : ℝ) {ζ : ℂ} (h : ζ ≠ 0) :
    (spread G ρ).eval ζ = ζ ^ G.natDegree * G.eval (phi ρ ζ) := by
  rw [spread, eval_finsetSum, eval_eq_sum_range (p := G), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk))
  have f : phi ρ ζ * ζ = -ρ / 4 * (1 - ζ) ^ 2 := by rw [phi]; field_simp
  rw [he, Nat.add_sub_cancel_left, pow_add]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
  calc _ = G.coeff k * ((-ρ / 4) * (1 - ζ) ^ 2) ^ k * ζ ^ e := by rw [mul_pow, ← pow_mul]; ring
    _ = _ := by rw [← f, mul_pow]; ring
theorem sum_low (N D K : ℕ) : ∑ i ∈ range K, (if i + N ≤ D then (11 : ℝ) ^ i else 0) ≤ 11 ^ D * (11 / 10) / 11 ^ N := by
  rw [← sum_filter]
  by_cases h : N ≤ D
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    refine (sum_le_sum_of_subset_of_nonneg (t := range (e + 1)) (fun i hi => ?_) fun _ _ _ => by positivity).trans ?_
    · have := (mem_filter.1 hi).2
      exact mem_range.2 (by omega)
    · rw [geom_sum_eq (by norm_num), pow_add (11 : ℝ) N, mul_assoc, mul_div_cancel_left₀ _ (by positivity), pow_succ]
      linarith
  · rw [filter_eq_empty_iff.2 fun i _ => by omega, sum_empty]; positivity
theorem sum_high (N D K : ℕ) :
    ∑ i ∈ range K, (if D + N ≤ i then (1 / 11 : ℝ) ^ i else 0) ≤ (1 / 11) ^ D * (11 / 10) / 11 ^ N := by
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg (t := Ico (D + N) K) (fun i hi => ?_) fun _ _ _ => by positivity).trans ?_
  · exact mem_Ico.2 ⟨(mem_filter.1 hi).2, mem_range.1 (mem_filter.1 hi).1⟩
  · refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans_eq ?_
    rw [pow_add, one_div_pow (11 : ℝ) N]; ring
theorem far {N D m i : ℕ} (hm : m + D = N + 2 * N * D) (h : 2 * N ∣ m + i) : D + N ≤ i ∨ i + N ≤ D := by
  by_contra c
  have d : (2 * N : ℤ) ∣ N + i - D := by
    have e : (N + i - D : ℤ) = (m + i : ℕ) - 2 * N * D := by
      have : (m : ℤ) + D = N + 2 * N * D := by exact_mod_cast hm
      push_cast; linarith
    rw [e]
    exact dvd_sub (by exact_mod_cast h) (dvd_mul_right _ _)
  have := Int.le_of_dvd (by omega) d
  omega
end Rime.Lemmas.OneRound.Mark.Node
