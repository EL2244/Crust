import Graupel.Proof.GLawGVUTab
import Graupel.Proof.Rejection.HermMehlerF0
import Graupel.Proof.Rejection.HermMehlerPt2
open Finset
namespace Mldsa.LawG.At120
open Mldsa.LawG.VU (LU)

noncomputable def rho : ℝ := √(120 / 121)
theorem rho_sq : rho ^ 2 = 120 / 121 := Real.sq_sqrt (by norm_num)
theorem rho_pos : 0 < rho := Real.sqrt_pos.2 (by norm_num)
theorem rho_lt : rho < 1 := by nlinarith [rho_sq, rho_pos]

theorem d_sq (k : ℕ) : LU.d rho k ^ 2 = LU.d VU.rho k ^ 2 * (485 / 484) ^ k := by
  unfold Law.d Law.c; split_ifs
  · simp
  · rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, pow_mul, rho_sq, VU.rho_sq,
      show (120 / 121 : ℝ) = 96 / 97 * (485 / 484) by norm_num, mul_pow]
    ring

theorem mehler_across {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) (τ : ℝ) : mehler' z τ (-τ) ≤ (√(1 - z ^ 2))⁻¹ := by
  unfold mehler'
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have hz : 0 < 1 - z ^ 2 := by nlinarith
  rw [neg_div, neg_add_le_iff_le_add, add_zero, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg h0 (sq_nonneg τ), mul_nonneg (mul_nonneg h0 h0) (sq_nonneg τ)]

theorem tail_even {Ω : Type} [Fintype Ω] (L : Law Ω) {ρ y z : ℝ} (K n : ℕ) (hy : 0 ≤ y) (hz : 0 < z) (hq : y * ρ ^ 2 ≤ z)
    (hz1 : z < 1) : ∑ k ∈ range n, L.c ρ (K + k) ^ 2 * y ^ (K + k) ≤
      (y * ρ ^ 2 / z) ^ K * L.E fun τ => (mehler' z τ τ + mehler' z τ (-τ)) / 2 := by
  set q := y * ρ ^ 2 with hqd
  have hq0 : 0 ≤ q := by positivity
  set a : ℕ → ℝ := fun k => ∑ ω, L.w ω *
    ((z ^ k * h' k (L.val ω) * h' k (L.val ω) + z ^ k * h' k (L.val ω) * h' k (-L.val ω)) / 2) with ha
  have hs : HasSum a (L.E fun τ => (mehler' z τ τ + mehler' z τ (-τ)) / 2) :=
    hasSum_sum fun ω _ => (((herm_mehler' z _ _ hz.le hz1).add (herm_mehler' z _ _ hz.le hz1)).div_const 2).mul_left _
  have hneg : ∀ k x, h' k (-x) = (-1) ^ k * h' k x := fun k x => by rw [h', h', herm_parity]; ring
  have even : ∀ k, Even k → a k = z ^ k * ∑ ω, L.w ω * h' k (L.val ω) ^ 2 := fun k hk => by
    rw [mul_sum]; exact sum_congr rfl fun ω _ => by rw [hneg, hk.neg_one_pow]; ring
  have odd : ∀ k, Odd k → a k = 0 := fun k hk => sum_eq_zero fun ω _ => by rw [hneg, hk.neg_one_pow]; ring
  have key : ∀ k, L.c ρ k ^ 2 * y ^ k ≤ (q / z) ^ k * a k ∧ 0 ≤ a k := fun k => by
    rcases Nat.even_or_odd k with hk | hk
    · have e1 : L.c ρ k ^ 2 * y ^ k = q ^ k * (L.E (h' k)) ^ 2 := by
        rw [Law.c, hqd, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]; ring
      have e2 : (q / z) ^ k * a k = q ^ k * ∑ ω, L.w ω * h' k (L.val ω) ^ 2 := by
        rw [even k hk, div_pow]; field_simp
      refine ⟨e1 ▸ e2 ▸ mul_le_mul_of_nonneg_left (L.sq_sum_le _) (by positivity), ?_⟩
      rw [even k hk]
      exact mul_nonneg (by positivity) (sum_nonneg fun ω _ => mul_nonneg (L.w_nonneg ω) (sq_nonneg _))
    · rw [odd k hk, (herm_lowcoeffs _ L ρ).2.2.2 k hk]; simp
  have r0 : 0 ≤ q / z := by positivity
  have r1 : q / z ≤ 1 := (div_le_one hz).2 hq
  calc _ ≤ ∑ k ∈ range n, (q / z) ^ K * a (K + k) := sum_le_sum fun k _ => (key _).1.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one r0 r1 (by omega)) (key _).2)
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (sum_le_hasSum (range (K + n)) (fun k _ => (key k).2) hs)) (by positivity)
      rw [sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun k _ => (key k).2)

theorem mean_kernel : LU.E (fun τ => (mehler' (4095 / 4096) τ τ + mehler' (4095 / 4096) τ (-τ)) / 2) ≤ 124 := by
  have h1 : (√(1 - (4095 / 4096 : ℝ) ^ 2))⁻¹ ≤ 4526 / 100 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have h2 := VU.exp_half_sq_le
  have h3 : LU.E (fun τ => (mehler' (4095 / 4096) τ τ + mehler' (4095 / 4096) τ (-τ)) / 2) ≤
      ∑ ω, (2263 / 100 * (LU.w ω * Real.exp (LU.val ω ^ 2 / 2)) + 2263 / 100 * LU.w ω) := by
    refine sum_le_sum fun ω _ => ?_
    have a := (mehler_across (z := 4095 / 4096) (by norm_num) (by norm_num) (LU.val ω)).trans h1
    have b : mehler' (4095 / 4096) (LU.val ω) (LU.val ω) ≤ 4526 / 100 * Real.exp (LU.val ω ^ 2 / 2) := by
      rw [mehler_diag (by norm_num) (by norm_num)]
      refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by norm_num)
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith [sq_nonneg (LU.val ω)]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add b a) (LU.w_nonneg ω)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, LU.sum_w] at h3
  unfold Law.E at h2 h3 ⊢
  linarith

def horner (a b : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: l => r.1 * 2 ^ (256 - r.2) + (horner a b l * a / b + 1)

theorem horner_ge (a b : ℕ) (hb : 0 < b) (l : List (ℕ × ℕ)) :
    ∑ j ∈ range l.length, (Tab.bq l j : ℝ) * (a / b) ^ j ≤ horner a b l / 2 ^ 256 := by
  induction l with
  | nil => simp [horner]
  | cons r l ih =>
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have e : ∀ j, (Tab.bq (r :: l) (j + 1) : ℝ) * (a / b) ^ (j + 1) = Tab.bq l j * (a / b) ^ j * (a / b) := fun j => by
      rw [pow_succ, ← mul_assoc]; rfl
    have h0 : (Tab.bq (r :: l) 0 : ℝ) ≤ r.1 * 2 ^ (256 - r.2) / 2 ^ 256 := by
      have : (2 : ℝ) ^ 256 ≤ 2 ^ (256 - r.2) * 2 ^ r.2 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      simp only [Tab.bq, List.getD_cons_zero]; push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h1 : (horner a b l : ℝ) * (a / b) ≤ (horner a b l * a / b + 1 : ℕ) := by
      rw [← mul_div_assoc, div_le_iff₀ hb']
      exact_mod_cast (Nat.lt_div_mul_add hb).le.trans (le_of_eq (by ring))
    rw [List.length_cons, sum_range_succ', pow_zero, mul_one, sum_congr rfl fun j _ => e j, ← sum_mul, horner,
      Nat.cast_add, add_div, add_comm]
    refine add_le_add (by push_cast; exact h0) ?_
    calc _ ≤ horner a b l / 2 ^ 256 * (a / b : ℝ) := mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ _ := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h1 (by positivity)

end Mldsa.LawG.At120
