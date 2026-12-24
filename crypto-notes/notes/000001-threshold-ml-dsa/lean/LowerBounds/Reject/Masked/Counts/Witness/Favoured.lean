import LowerBounds.Reject.Masked.Counts.Witness.Best
import LowerBounds.Reject.Masked.Witness.Apart
import LowerBounds.Reject.Masked.Witness.Always
import LowerBounds.Reject.Masked.Witness.Tails
/-! # Independent parts at 17 signers, and a set that a sharing favours -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked.Counts LowerBounds.Reject.Masked.Witness.Even
open LowerBounds.Reject.Gauss (negacyclic width65 Hard discount)
open scoped ENNReal NNReal

namespace Favoured
variable {T M : ℕ} {D : Type} [MeasurableSpace D]

theorem base_idle (data : Measure D) (c : D → Fin 256 → ℤ) (a : Fin M → ℝ) (ρ₁ ρ₂ : ℝ) :
    (idle T data c a ρ₁ ρ₂).base 49 = 1280 * 49 * ρ₁ ^ 2 / 124000 ^ 2 + 1536 * 49 * ρ₂ ^ 2 / 24500 ^ 2 := by
  simp [Model.base, idle, width65, Fin.sum_univ_succ]; ring

theorem le_discount {R : ℕ} {w : Fin R → ℝ} (h0 : ∀ r, 0 ≤ w r) (h1 : ∑ r, w r = 1) {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (h : 2 * t < n) : 1 - 2 * t / n ≤ discount n t w := by
  have hp : 0 < 1 - 2 * t / n := by rwa [sub_pos, div_lt_one hn]
  have e := rpow_sum_of_pos hp w univ
  rw [h1, rpow_one] at e
  rw [e]
  refine prod_le_prod₀ (fun r _ => by positivity) fun r _ => rpow_le_rpow hp.le (sub_le_sub_left ?_ _) (h0 r)
  have : w r ≤ 1 := h1 ▸ single_le_sum (fun r _ => h0 r) (mem_univ r)
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by linarith) this) hn.le

theorem inv_tail : √(1 / tail 7) ≤ 1600000 := by
  have h := Tails.le_tail (K := 7) (δ := 1 / 5) (by norm_num) (by norm_num)
  have h1 : √(2 * π) ≤ 2.51 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d2]⟩
  have h2 : exp 26 ≤ 2e11 := by
    rw [show (26 : ℝ) = (26 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 26).trans (by norm_num)
  have h3 : 1 / (2.51 * 2e11) ≤ gaussianPDFReal 0 1 (7 + 1 / 5) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_exp.2 (show -26 ≤ _ by norm_num)) (by positivity))
    rw [exp_neg, ← mul_inv, one_div]
    exact inv_anti₀ (by positivity) (mul_le_mul h1 h2 (exp_pos _).le (by norm_num))
  refine sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  rw [div_le_iff₀ (Tails.tail_pos (by norm_num))]
  norm_num at h3 h ⊢
  linarith

/-- The joint cut on independent parts at 17 signers. -/
def cut17 (data : Measure D) (c : D → Fin 256 → ℤ) : Model 17 11 256 17 D :=
  cutTest (idle 17 data c (fun _ => 1) 6.3 1.41) (own 17) (Real.toNNReal 0.0474)

theorem cut17_facts (data : Measure D) [IsProbabilityMeasure data] {c : D → Fin 256 → ℤ} (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) : (cut17 data c).Ok 49 ∧ 1 / 22 ≤ (cut17 data c).pass ∧
      ∀ (ι : Type) (miss : ι → Finset (Fin 17)) (lack : ι → Fin 17 → ℝ), (∀ J, (miss J).Nonempty) →
        (∀ J h, h ∉ miss J → lack J h = 0) → KeyFree (cut17 data c) miss lack (1 / 2 ^ 64) := by
  have hS := idle_ok (T := 17) data hm hc (fun _ : Fin 17 => 1) 6.3 1.41
  have hg : ((Real.toNNReal 0.0474 : ℝ≥0) : ℝ) = 0.0474 := Real.coe_toNNReal _ (by norm_num)
  obtain ⟨h1, h2⟩ := apart_cut hS rfl (g := Real.toNNReal 0.0474) (μ := 1.187 ^ 5 * 1.248 ^ 6) (ε := 1 / 2 ^ 64) (s := 24)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j d => Gauss.moment_equal (T := 17) (data := PMF.pure ()) (c := fun _ => c d) (acc := fun _ _ => 0) (by norm_num)
      (fun _ => hc d) 24 (y₁ := 0.9367) (y₂ := 0.9188) (X₁ := 1.187) (X₂ := 1.248) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) j ())
    (by rw [hg]; exact Gauss.error_le (by norm_num) (by positivity) (by norm_num))
  refine ⟨cutTest_ok hS _ _, le_trans ?_ h1, h2⟩
  rw [hg]
  exact_mod_cast Gauss.one_div_le_ofReal (N := 22) (by norm_num) (by norm_num)

end Favoured
open Favoured

/-- **Witness for the first level alone.** At 17 of 17 with independent parts, for any data and ML-DSA-65 challenges, at the
reference widths, the hard pair `(1.41, 6.3)` and error `2^-64`, the joint cut meets every premise of `FirstLevel`. It passes
at least once in 22 attempts, and the bound at these numbers lies under 1/9. -/
theorem witness_first (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (S : Model 17 11 256 17 D) (X : Chain 17 17 0 (Fin 17)) (Ξ : Fin 17 → EuclideanSpace ℝ (Fin 17 ⊕ Fin 17))
      (τ ε K κ lam ς : ℝ), S.data = data ∧ (∀ d, S.chal d = negacyclic (c d)) ∧ S.width = width65 ∧
      (∀ r, S.spread r = if r.val < 5 then 6.3 else 1.41) ∧ ε = 1 / 2 ^ 64 ∧ 1 / 22 ≤ S.pass ∧
      S.Ok τ ∧ X.Ok S.key ∧ X.Shift Ξ ∧ 0 < ε ∧ KeyFree S X.miss X.lack ε ∧
      0 < K ∧ 0 < κ ∧ 0 < lam ∧ X.Gap lam ∧ X.Peak Ξ ς ∧ ς ≤ 1 ∧
      let b := (17 : ℕ) * √(value Ξ * S.base τ)
      let j := max 1 (κ / 2)
      let x₁ := (1 + √(1 / tail K)) * √((17 : ℕ) * ε / lam)
      (∀ r, 2 * j * τ * S.weight τ r < (256 : ℕ)) ∧ κ ≤ depth K κ * b * √(discount (256 : ℕ) (j * τ * ς) (S.weight τ)) ∧
      x₁ < 1 ∧ exp (-κ) / (1 - x₁) ^ 2 < 1 / 9 := by
  obtain ⟨h1, h2, h3⟩ := cut17_facts data hm hc
  refine ⟨cut17 data c, level 17, (level 17).padded, 49, 1 / 2 ^ 64, 7, 2.3, 1, 1 / (17 : ℕ), rfl, fun _ => rfl, rfl,
    fun _ => rfl, rfl, h2, h1, level_ok, level_shift, by norm_num,
    h3 _ _ _ (fun J => singleton_nonempty J) fun J h hh => Pi.single_eq_of_ne (by simpa [level] using hh) _,
    by norm_num, by norm_num, one_pos, level_gap, level_peak (by norm_num), by norm_num, ?_⟩
  have hb : (cut17 data c).base 49 = 1280 * 49 * 6.3 ^ 2 / 124000 ^ 2 + 1536 * 49 * 1.41 ^ 2 / 24500 ^ 2 :=
    base_idle (T := 17) data c (fun _ : Fin 17 => 1) 6.3 1.41
  have hb0 : 0 < (cut17 data c).base 49 := by rw [hb]; norm_num
  have w0 : ∀ r, 0 ≤ (cut17 data c).weight 49 r := fun r => by unfold Model.weight; positivity
  have w1 : ∑ r, (cut17 data c).weight 49 r = 1 := by
    simp only [Model.weight, ← sum_div]; exact div_self hb0.ne'
  have ej : max (1 : ℝ) (2.3 / 2) = 1.15 := by norm_num
  have d1 := le_discount w0 w1 (n := (256 : ℕ)) (t := 1.15 * 49 * (1 / (17 : ℕ))) (by norm_num) (by norm_num) (by norm_num)
  have d2 : 0.98 ≤ √(discount (256 : ℕ) (1.15 * 49 * (1 / (17 : ℕ))) ((cut17 data c).weight 49)) :=
    le_sqrt_of_sq_le (le_trans (by norm_num) d1)
  have d3 := Tails.le_depth (K := 7) (κ := 2.3) (by norm_num) (by norm_num)
  have d4 : 0.0202 ≤ √(1 * (cut17 data c).base 49) := le_sqrt_of_sq_le (by rw [hb]; norm_num)
  have t2 : √(((17 : ℕ) : ℝ) * (1 / 2 ^ 64) / 1) ≤ 1 / 10 ^ 9 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have u := mul_le_mul (add_le_add_right inv_tail 1) t2 (sqrt_nonneg _) (by norm_num)
  simp only [ej, level_value (T := 17) (by norm_num)]
  refine ⟨fun r => ?_, ?_, by linarith, ?_⟩
  · have : (cut17 data c).weight 49 r ≤ 1 := w1 ▸ single_le_sum (fun r _ => w0 r) (mem_univ r)
    push_cast; linarith
  · exact le_trans (by norm_num) (mul_le_mul (mul_le_mul d3 (mul_le_mul_of_nonneg_left d4 (Nat.cast_nonneg 17))
      (by norm_num) (by linarith)) d2 (by norm_num) (by positivity))
  · generalize (1 + √(1 / tail 7)) * _ = x at u ⊢
    have e1 : (9.5 : ℝ) ≤ exp 2.3 := by
      have := add_one_le_exp (0.3 : ℝ)
      rw [show (2.3 : ℝ) = 1 + 1 + 0.3 by norm_num, exp_add, exp_add]
      nlinarith [exp_one_gt_d9, mul_le_mul exp_one_gt_d9.le exp_one_gt_d9.le (by norm_num) (exp_pos 1).le]
    have e2 : exp (-2.3) ≤ 1 / 9.5 := by rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) e1
    have e3 : (0.99 : ℝ) ^ 2 ≤ (1 - x) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [div_lt_iff₀ (by linarith)]
    linarith

/-- **The count for all sharings binds some set, and not each.** For any set `S₀` of 17 among 25, a sharing and tests meet
every premise of `AnySharing`, and `S₀` passes at least once in 22 attempts. -/
theorem control_favoured (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data]
    (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) (S₀ : Sets 25 17) :
    ∃ (a : Fin 17 → ℝ) (ψ : Sets 25 (17 - 1) → Fin 17 → ℝ) (P : Sets 25 17 → Model 17 11 256 17 D),
      Sharing a ψ ∧ Hard 1.41 6.3 ∧ (∀ S, Signs a ψ 6.3 1.41 S (P S)) ∧ 1 / 22 ≤ (P S₀).pass := by
  classical
  obtain ⟨h1, h2, h3⟩ := cut17_facts data hm hc
  choose k hk using miss_nonempty (N := 25) (T := 17) (by norm_num) S₀
  have hS := idle_ok (T := 17) data hm hc (fun _ : Fin 17 => 1) 6.3 1.41
  refine ⟨fun _ => 1, fun J => own 17 (k J), fun S => if S = S₀ then cut17 data c else idle 17 data c (fun _ => 1) 6.3 1.41,
    fun J => by simp [own], Gauss.hard_vertex, fun S => ?_, by simpa using h2⟩
  beta_reduce
  split_ifs with h
  · subst h
    exact ⟨h1, rfl, rfl, fun _ => rfl, h3 _ _ _ (miss_nonempty (by norm_num) S) fun J h hh =>
      Pi.single_eq_of_ne (ne_of_mem_of_not_mem (hk J) hh).symm _⟩
  · refine ⟨hS, rfl, rfl, fun _ => rfl, fun J => ?_⟩
    obtain ⟨j, hj⟩ := miss_nonempty (N := 25) (T := 17) (by norm_num) S J
    obtain ⟨G, hG, h⟩ := near hS ⟨j, hj⟩ (ψ := own 17 (k J)) (v := Pi.single j fun _ => 1) (by simp [idle])
      (fun h hh => by rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hh).symm, zero_dotProduct]) 0
    exact ⟨G, hG, h.trans (by simp [idle, Gauss.hell])⟩

end LowerBounds.Reject.Masked.Witness
