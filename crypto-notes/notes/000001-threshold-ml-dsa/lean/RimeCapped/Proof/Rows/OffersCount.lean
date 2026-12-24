import RimeCapped.Proof.Rows.OffersPacked
/-! # The program bounds the number of score vectors under the bound -/
namespace RimeCapped.Rows.Packed
open Polynomial Finset
open Common.Smoothing (force_eq)

theorem div_le_succ (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ (a / b + 1 : ℕ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le
theorem tilt_pow (r : ℝ) (m : ℕ) : (C r * X) ^ m = monomial m (r ^ m) := by rw [mul_pow, ← C_pow, C_mul_X_pow_eq_monomial]
theorem geometric (Y : ℝ[X]) (j : ℕ) : (1 + Y ^ 2 ^ j) * ∑ i ∈ range (2 ^ j), Y ^ i = ∑ i ∈ range (2 ^ (j + 1)), Y ^ i := by
  rw [pow_succ, mul_two, sum_range_add, add_mul, one_mul, mul_sum]
  simp only [pow_add]
variable {n : ℕ} {k : ℕ → Bool}
theorem spread_sound (hn : n ≤ 2 ^ 18) (ρ : ℕ) : ∀ (j : ℕ) {a : ℕ} {F : ℝ[X]}, Above n a F → spread (ones n) ρ j a k = true →
    ∃ c, Above n c (F * ∑ i ∈ range (2 ^ j), (C (ρ / 2 ^ 24 : ℝ) * X) ^ i) ∧ k c = true
  | 0, a, F, ha, h => ⟨a, by simpa using ha, h⟩
  | j + 1, a, F, ha, h => by
    simp only [spread, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    generalize hc : (ρ ^ 2 ^ j * 2 ^ 52) >>> (24 * 2 ^ j) + 1 = c at h
    have up : (ρ / 2 ^ 24 : ℝ) ^ 2 ^ j * 2 ^ 52 ≤ c := by
      have := div_le_succ (ρ ^ 2 ^ j * 2 ^ 52) (b := 2 ^ (24 * 2 ^ j)) (by positivity)
      rw [← Nat.shiftRight_eq_div_pow, hc] at this
      refine le_trans (le_of_eq ?_) this
      rw [div_pow, ← pow_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_mul_div]
    have hb := above_sum (n := n) (univ : Finset (Fin 2)) ![0, 2 ^ j] ![2 ^ 52, c] ![1, (ρ / 2 ^ 24 : ℝ) ^ 2 ^ j]
      (by rw [Fin.forall_fin_two]; exact ⟨zero_le_one, by show 0 ≤ (ρ / 2 ^ 24 : ℝ) ^ 2 ^ j; positivity⟩)
      (by rw [Fin.forall_fin_two]; exact ⟨by norm_num, up⟩) (by rw [Fin.sum_univ_two]; show 2 ^ 52 + c < _; omega)
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hb
    replace hb : Above n (2 ^ 52 * (2 ^ 128) ^ 0 + c * (2 ^ 128) ^ 2 ^ j) (monomial 0 1 + monomial (2 ^ j) ((ρ / 2 ^ 24 : ℝ) ^ 2 ^ j)) := hb
    rw [pow_zero, mul_one, monomial_zero_one, ← tilt_pow] at hb
    obtain ⟨d, hd, h⟩ := mul_sound hn ha hb h.2
    rw [← geometric, ← mul_assoc]
    exact spread_sound hn ρ j hd h

/-- The coefficient at S counts the vectors whose scores sum to at most S. -/
theorem count_le_coeff {ι : Type} [Fintype ι] (sc : ι → ℕ) {r y : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) (N : ℕ) {S K : ℕ} (hK : S < K) :
    #{b : Fin N → ι | ∑ p, sc (b p) ≤ S} * (y ^ N * r ^ S) ≤
      ((∑ b, monomial (sc b) (r ^ sc b * y)) ^ N * ∑ i ∈ range K, (C r * X) ^ i).coeff S := by
  have e : ∀ b : Fin N → ι, (∏ p, monomial (sc (b p)) (r ^ sc (b p) * y)) * ∑ i ∈ range K, (C r * X) ^ i =
      ∑ i ∈ range K, monomial (∑ p, sc (b p) + i) (y ^ N * r ^ (∑ p, sc (b p) + i)) := fun b => by
    have f : ∀ s, monomial s (r ^ s * y) = C y * (C r * X) ^ s := fun s => by rw [tilt_pow, C_mul_monomial, mul_comm]
    simp only [f]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_add, tilt_pow, ← C_pow, C_mul_monomial]
  rw [Fintype.sum_pow, sum_mul, finset_sum_coeff, card_filter, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [e, finset_sum_coeff]
  have pos : ∀ i ∈ range K, 0 ≤ (monomial (∑ p, sc (b p) + i) (y ^ N * r ^ (∑ p, sc (b p) + i))).coeff S := fun i _ => by
    rw [coeff_monomial]; split_ifs <;> positivity
  split_ifs with h
  · refine le_trans (le_of_eq ?_) (single_le_sum pos (a := S - ∑ p, sc (b p)) (mem_range.2 (by omega)))
    rw [Nat.add_sub_cancel' h, coeff_monomial, if_pos rfl, Nat.cast_one, one_mul]
  · rw [Nat.cast_zero, zero_mul]; exact sum_nonneg pos
theorem sum_val {M : Type} [AddCommMonoid M] : ∀ (L : ℕ) [NeZero L] (f : ℕ → M), ∑ b : ZMod L, f b.val = ∑ b ∈ range L, f b
  | L + 1, _, f => Fin.sum_univ_eq_sum_range f (L + 1)
theorem finish {c d z L ρ : ℝ} {N S : ℕ} (hz : 0 < z) (hρ : 0 < ρ) (h : c * ((2 ^ 32 / z) ^ N * (ρ / 2 ^ 24) ^ S) * 2 ^ 52 ≤ d)
    (h' : d * z ^ N * 2 ^ 14 * (2 ^ 24) ^ S ≤ 2 ^ 52 * (L * 2 ^ 32) ^ N * ρ ^ S) : c * 2 ^ 14 ≤ L ^ N := by
  rw [div_pow, div_pow] at h
  rw [mul_pow] at h'
  have a : (0 : ℝ) < z ^ N := by positivity
  have b : (0 : ℝ) < (2 ^ 24) ^ S := by positivity
  have u : (0 : ℝ) < (2 ^ 32) ^ N := by positivity
  have v : (0 : ℝ) < ρ ^ S := by positivity
  generalize z ^ N = A, ((2 : ℝ) ^ 24) ^ S = B, ((2 : ℝ) ^ 32) ^ N = U, ρ ^ S = V, L ^ N = W at *
  have := mul_le_mul_of_nonneg_right h (show 0 ≤ A * 2 ^ 14 * B by positivity)
  rw [show c * (U / A * (V / B)) * 2 ^ 52 * (A * 2 ^ 14 * B) = c * 2 ^ 14 * (2 ^ 52 * U * V) by field_simp] at this
  exact le_of_mul_le_mul_right (this.trans (by linarith)) (show 0 < 2 ^ 52 * U * V by positivity)

theorem check_sound {L : ℕ} [NeZero L] {sc : ℕ → ℕ} {S ρ z J : ℕ} (h : check L sc S ρ z J = true) :
    (#{b : Fin (6 * 256) → ZMod L | ∑ p, sc (b p).val ≤ S} : ℝ) * 2 ^ 14 ≤ (L : ℝ) ^ 1536 := by
  simp only [check, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hρ, hz, hJ, hS, hw⟩, h⟩ := h
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hn : S + 1 ≤ 2 ^ 18 := hS
  have hf := above_sum (n := S + 1) (range L) sc (fun b => weight ρ z (sc b)) (fun b => (ρ / 2 ^ 24 : ℝ) ^ sc b * (2 ^ 32 / z))
    (fun b => by positivity) (fun b => by
      refine le_trans (le_of_eq ?_) (div_le_succ (ρ ^ sc b * 2 ^ 84) (b := 2 ^ (24 * sc b) * z) (by positivity))
      rw [div_pow, ← pow_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      field_simp) hw
  obtain ⟨g2, h2, h⟩ := mul_sound hn hf hf h
  obtain ⟨g3, h3, h⟩ := mul_sound hn h2 hf h
  obtain ⟨g4, h4, h⟩ := squares_sound hn 9 h3 h
  obtain ⟨g5, h5, h⟩ := spread_sound hn ρ J h4 h
  have d := h5.digit (Nat.lt_succ_self S)
  have e : ∀ F : ℝ[X], (F * F * F) ^ 2 ^ 9 = F ^ (6 * 256) := fun F => by rw [← sq, ← pow_succ, ← pow_mul]; exact congrArg _ (by norm_num)
  rw [e, ← sum_val L fun b => monomial (sc b) ((ρ / 2 ^ 24 : ℝ) ^ sc b * (2 ^ 32 / z))] at d
  have c (N : ℕ) := count_le_coeff (fun b : ZMod L => sc b.val) (r := ρ / 2 ^ 24) (y := 2 ^ 32 / z) (by positivity) (by positivity) N hJ
  have h' := (Nat.cast_le (α := ℝ)).2 (of_decide_eq_true h)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  exact finish (N := 1536) hz' hρ' ((mul_le_mul_of_nonneg_right (c (6 * 256)) (by positivity)).trans d) h'
end RimeCapped.Rows.Packed
