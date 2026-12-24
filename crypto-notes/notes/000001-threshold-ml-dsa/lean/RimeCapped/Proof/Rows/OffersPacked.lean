import RimeCapped.Proof.Rows.OffersProgram
/-! # Packed polynomials bound real polynomials from above -/
namespace RimeCapped.Rows.Packed
open Polynomial Finset
open Common.Smoothing (force_eq)

theorem digit_eval {B : ℕ} (hB : 0 < B) : ∀ (s : ℕ) (P : ℕ[X]), (∀ i ≤ s, P.coeff i < B) → P.eval B / B ^ s % B = P.coeff s
  | 0, P, h => by
    conv_lhs => rw [← X_mul_divX_add P, eval_add, eval_mul, eval_X, eval_C, pow_zero, Nat.div_one, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (h 0 le_rfl)
  | s + 1, P, h => by
    conv_lhs => rw [← X_mul_divX_add P, eval_add, eval_mul, eval_X, eval_C, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hB,
      Nat.div_eq_of_lt (h 0 (Nat.zero_le _)), add_zero]
    rw [digit_eval hB s P.divX fun i hi => by rw [coeff_divX]; exact h _ (by omega), coeff_divX]
theorem exists_poly (B : ℕ) : ∀ n N : ℕ, ∃ P : ℕ[X], P.eval B = N ∧ ∀ s < n, P.coeff s = N / B ^ s % B
  | 0, N => ⟨C N, eval_C, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, N => by
    obtain ⟨P, e, c⟩ := exists_poly B n (N / B)
    refine ⟨X * P + C (N % B), by rw [eval_add, eval_mul, eval_X, eval_C, e, Nat.div_add_mod], fun s hs => ?_⟩
    rcases s with _ | s
    · simp
    · rw [coeff_add, coeff_X_mul, coeff_C_succ, add_zero, c s (by omega), Nat.div_div_eq_div_mul, ← pow_succ']
/-- The polynomial with the coefficient c at the first n places. -/
noncomputable def flat (n c : ℕ) : ℕ[X] := ∑ s ∈ range n, monomial s c
theorem coeff_flat {n s : ℕ} (c : ℕ) (h : s < n) : (flat n c).coeff s = c := by
  simp [flat, finset_sum_coeff, coeff_monomial, h]
theorem eval_flat (n c : ℕ) : (flat n c).eval (2 ^ 128) = ones n * c := by
  rw [flat, eval_finset_sum, ones, ← Nat.geomSum_eq (by norm_num), sum_mul]
  exact sum_congr rfl fun s _ => by rw [eval_monomial, mul_comm]
theorem digit_mask {n s j : ℕ} (m : ℕ) (h : s < n) (hj : j ≤ 128) :
    (m &&& ones n * (2 ^ j - 1)) / (2 ^ 128) ^ s % 2 ^ 128 = m / (2 ^ 128) ^ s % 2 ^ j := by
  have lt : 2 ^ j - 1 < 2 ^ 128 := (Nat.sub_lt (by positivity) one_pos).trans_le (Nat.pow_le_pow_right two_pos hj)
  have d := digit_eval (B := 2 ^ 128) (by positivity) s (flat n (2 ^ j - 1)) fun i hi => by rwa [coeff_flat _ (hi.trans_lt h)]
  rw [eval_flat, coeff_flat _ h, ← pow_mul] at d
  rw [← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow, d, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hj)]
theorem digit_shift (M s : ℕ) : M >>> 52 / (2 ^ 128) ^ s % 2 ^ 76 = M / (2 ^ 128) ^ s % 2 ^ 128 / 2 ^ 52 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul,
    show 2 ^ 128 = 2 ^ 52 * 2 ^ 76 by norm_num, Nat.mod_mul_right_div_self]

/-- On the first n places, the digits of N bound the coefficients of F in the unit 2^-52. -/
def Above (n N : ℕ) (F : ℝ[X]) : Prop := ∃ P : ℕ[X], P.eval (2 ^ 128) = N ∧
  ∀ s < n, P.coeff s < 2 ^ 53 ∧ 0 ≤ F.coeff s ∧ F.coeff s * 2 ^ 52 ≤ P.coeff s
variable {n a b : ℕ} {F G : ℝ[X]} {k : ℕ → Bool}
theorem mul_sound (hn : n ≤ 2 ^ 18) (ha : Above n a F) (hb : Above n b G) (h : mul (ones n) a b k = true) :
    ∃ c, Above n c (F * G) ∧ k c = true := by
  obtain ⟨P, rfl, hP⟩ := ha
  obtain ⟨Q, rfl, hQ⟩ := hb
  simp only [mul, force_eq, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨_, ?_, h.2⟩
  have small : ∀ s < n, (P * Q).coeff s ≤ 2 ^ 18 * (2 ^ 53 * 2 ^ 53) := fun s hs => by
    rw [coeff_mul]
    refine (sum_le_card_nsmul _ _ (2 ^ 53 * 2 ^ 53) fun x hx => ?_).trans ?_
    · have := mem_antidiagonal.1 hx
      exact Nat.mul_le_mul (hP _ (by omega)).1.le (hQ _ (by omega)).1.le
    · rw [Nat.card_antidiagonal, smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have e : P.eval (2 ^ 128) * Q.eval (2 ^ 128) + ones n * 2 ^ 52 = (P * Q + flat n (2 ^ 52)).eval (2 ^ 128) := by
    rw [eval_add, eval_mul, eval_flat]
  rw [e] at h ⊢
  obtain ⟨R, eR, cR⟩ := exists_poly (2 ^ 128) n ((P * Q + flat n (2 ^ 52)).eval (2 ^ 128) >>> 52 &&& ones n * (2 ^ 53 - 1))
  refine ⟨R, eR, fun s hs => ⟨?_, ?_, ?_⟩⟩
  · rw [cR s hs, digit_mask _ hs (by norm_num)]; exact Nat.mod_lt _ (by positivity)
  · rw [coeff_mul]
    exact sum_nonneg fun x hx => have := mem_antidiagonal.1 hx; mul_nonneg (hP _ (by omega)).2.1 (hQ _ (by omega)).2.1
  · rw [cR s hs, ← h.1, digit_mask _ hs (by norm_num), digit_shift, digit_eval (by positivity) s _ fun i hi => by
      rw [coeff_add, coeff_flat _ (hi.trans_lt hs)]; have := small i (hi.trans_lt hs); omega, coeff_add, coeff_flat _ hs]
    have up : (P * Q).coeff s ≤ ((P * Q).coeff s + 2 ^ 52) / 2 ^ 52 * 2 ^ 52 := by omega
    have up' : ((P * Q).coeff s : ℝ) ≤ (((P * Q).coeff s + 2 ^ 52) / 2 ^ 52 : ℕ) * 2 ^ 52 := by exact_mod_cast up
    refine le_of_mul_le_mul_right (le_trans ?_ up') (by positivity)
    rw [coeff_mul, coeff_mul, Nat.cast_sum, sum_mul, sum_mul]
    refine sum_le_sum fun x hx => ?_
    have := mem_antidiagonal.1 hx
    have p := hP x.1 (by omega); have q := hQ x.2 (by omega)
    rw [Nat.cast_mul, show F.coeff x.1 * G.coeff x.2 * 2 ^ 52 * 2 ^ 52 = (F.coeff x.1 * 2 ^ 52) * (G.coeff x.2 * 2 ^ 52) by ring]
    exact mul_le_mul p.2.2 q.2.2 (mul_nonneg q.2.1 (by positivity)) (Nat.cast_nonneg _)
theorem squares_sound (hn : n ≤ 2 ^ 18) : ∀ (i : ℕ) {a : ℕ} {F : ℝ[X]}, Above n a F → squares (ones n) i a k = true →
    ∃ c, Above n c (F ^ 2 ^ i) ∧ k c = true
  | 0, a, F, ha, h => ⟨a, by rwa [pow_zero, pow_one], h⟩
  | i + 1, a, F, ha, h => by
    obtain ⟨c, hc, h⟩ := mul_sound hn ha ha h
    rw [pow_succ', pow_mul, sq]
    exact squares_sound hn i hc h
/-- A sum of monomials, with weights that are rounded up. -/
theorem above_sum {ι : Type} (S : Finset ι) (e u : ι → ℕ) (x : ι → ℝ) (h0 : ∀ i, 0 ≤ x i) (hx : ∀ i, x i * 2 ^ 52 ≤ u i)
    (hu : ∑ i ∈ S, u i < 2 ^ 53) : Above n (∑ i ∈ S, u i * (2 ^ 128) ^ e i) (∑ i ∈ S, monomial (e i) (x i)) := by
  refine ⟨∑ i ∈ S, monomial (e i) (u i), by rw [eval_finset_sum]; simp only [eval_monomial], fun s _ => ?_⟩
  simp only [finset_sum_coeff, coeff_monomial]
  refine ⟨(sum_le_sum fun i _ => ?_).trans_lt hu, sum_nonneg fun i _ => ?_, ?_⟩
  · split_ifs <;> simp
  · split_ifs <;> simp [h0]
  · rw [Nat.cast_sum, sum_mul]
    exact sum_le_sum fun i _ => by split_ifs <;> simp [hx]
theorem Above.digit {s : ℕ} (ha : Above n a F) (hs : s < n) : F.coeff s * 2 ^ 52 ≤ (a / (2 ^ 128) ^ s % 2 ^ 128 : ℕ) := by
  obtain ⟨P, rfl, hP⟩ := ha
  rw [digit_eval (by positivity) s P fun i hi => (hP i (hi.trans_lt hs)).1.trans (by norm_num)]
  exact (hP s hs).2.2
end RimeCapped.Rows.Packed
