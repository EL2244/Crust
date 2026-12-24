import Rime.Proof.Figures.Bridge
import Rime.Proof.Figures.Plan
import Rime.Proof.Lemmas.Hybrids.GResp
open Rime.Lemmas.Hybrids
noncomputable section
namespace Rime.Constants
open Classical Shared.Games Real
open scoped ENNReal
open Rime.Lemmas.Renyi.Resp (Psi)
theorem tsum_verdict (f : Verdict → ℝ≥0∞) : ∑' v, f v = f .accept + f .excuse + f .mark := by
  rw [tsum_eq_sum (s := {.accept, .excuse, .mark}) fun b hb => by cases b <;> simp at hb]
  simp [add_assoc]
theorem coin_true {r : ℝ} (h : r ≤ 1) : coin r true = .ofReal r := by
  rw [coin, Lemmas.Hybrids.coin_true]; exact min_eq_left (ENNReal.ofReal_le_one.2 h)
theorem coin_false {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ 1) : coin r false = .ofReal (1 - r) := by
  rw [coin, Lemmas.Hybrids.coin_false, min_eq_left (ENNReal.ofReal_le_one.2 h), ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
theorem three_apply {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (h : 0 < 1 - a - m) :
    three a m .accept = .ofReal a ∧ three a m .mark = .ofReal m ∧ three a m .excuse = .ofReal (1 - a - m) := by
  have h1 : 0 < 1 - a := by linarith
  have hr : m / (1 - a) ≤ 1 := by rw [div_le_one h1]; linarith
  have hr0 : 0 ≤ m / (1 - a) := by positivity
  have e (v : Verdict) : three a m v = .ofReal (1 - a) * ((if v = .excuse then .ofReal (1 - m / (1 - a)) else 0) +
      if v = .mark then .ofReal (m / (1 - a)) else 0) + .ofReal a * if v = .accept then 1 else 0 := by
    rw [three, PMF.bind_apply, tsum_bool, coin_true (by linarith), coin_false ha (by linarith), PMF.map_apply, tsum_bool,
      coin_true hr, coin_false hr0 hr]
    have pu : (pure Verdict.accept : PMF Verdict) v = if v = .accept then 1 else 0 := (PMF.pure_apply _ _).trans (by congr)
    cases v <;> simp [pu]
  refine ⟨by simp [e], ?_, ?_⟩
  · rw [e]; simp only [reduceCtorEq, if_false, if_true, zero_add, mul_zero, add_zero]
    rw [← ENNReal.ofReal_mul h1.le]; congr 1; field_simp
  · rw [e]; simp only [reduceCtorEq, if_false, if_true, mul_zero, add_zero]
    rw [← ENNReal.ofReal_mul h1.le]; congr 1; field_simp
theorem part_le {p q d ρ a : ℝ} (ha : 2 ≤ a) (hp : 0 ≤ p) (hq : 0 < q) (hd : |p - q| ≤ d) (hρ : d / q ≤ ρ) :
    p ^ a * q ^ (1 - a) ≤ q + a * (p - q) + a ^ 2 / 2 * exp (a * ρ) * (d ^ 2 / q) := by
  have ha0 : 0 ≤ a := by linarith
  have e : p ^ a * q ^ (1 - a) = q * (p / q) ^ a := by
    rw [rpow_sub hq, rpow_one, div_rpow hp hq.le]
    have : 0 < q ^ a := rpow_pos_of_pos hq a
    field_simp
  have hL : |p / q - 1| ≤ d / q := by
    rw [show p / q - 1 = (p - q) / q by field_simp, abs_div, abs_of_pos hq]; gcongr
  have h := Lemmas.Renyi.Resp.Psi_le_of_abs_le ha0 (div_nonneg hp hq.le) hL
  have h0 : 0 ≤ d / q := (abs_nonneg _).trans hL
  have h' : Psi a (p / q) ≤ a ^ 2 / 2 * exp (a * ρ) * (d / q) ^ 2 := by
    refine h.trans ?_
    have : exp (a * (d / q)) ≤ exp (a * ρ) := exp_le_exp.2 (mul_le_mul_of_nonneg_left hρ ha0)
    calc _ = a ^ 2 / 2 * exp (a * (d / q)) * (d / q) ^ 2 := by ring
      _ ≤ _ := by gcongr
  unfold Psi at h'
  rw [e]
  calc q * (p / q) ^ a ≤ q * (1 + a * (p / q - 1) + a ^ 2 / 2 * exp (a * ρ) * (d / q) ^ 2) := by gcongr; linarith
    _ = _ := by field_simp
theorem rpow_ofReal {p q a : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hq : 0 < q) :
    ENNReal.ofReal p ^ a * ENNReal.ofReal q ^ (1 - a) = .ofReal (p ^ a * q ^ (1 - a)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hp ha, ENNReal.ofReal_rpow_of_pos hq, ← ENNReal.ofReal_mul (by positivity)]
theorem three_holds : Three := by
  intro p a M m y η ha hM hm hq hy hη h1 h2 qe
  have hM0 : 0 < M := by linarith
  obtain ⟨t1, t2, t3⟩ := three_apply (a := 1 / M) (by positivity) hm.le hq
  obtain ⟨x, hx⟩ : ∃ x : Verdict → ℝ, x = fun v => (p v).toReal := ⟨_, rfl⟩
  have px (v) : p v = .ofReal (x v) := by rw [hx, ENNReal.ofReal_toReal (p.apply_ne_top v)]
  have x0 (v) : 0 ≤ x v := by rw [hx]; exact ENNReal.toReal_nonneg
  have sum : x .accept + x .excuse + x .mark = 1 := by
    have := p.tsum_coe
    rw [tsum_verdict, px, px, px, ← ENNReal.ofReal_add (x0 _) (x0 _), ← ENNReal.ofReal_add (add_nonneg (x0 _) (x0 _)) (x0 _),
      ENNReal.ofReal_eq_one] at this
    exact this
  have e1 : (p .accept).toReal = x .accept := by rw [hx]
  have e2 : (p .mark).toReal = x .mark := by rw [hx]
  rw [e1] at h1; rw [e2] at h2
  have d1 : |x .accept - 1 / M| ≤ y / M := by
    rw [show x .accept - 1 / M = (M * x .accept - 1) / M by field_simp, abs_div, abs_of_pos hM0]; gcongr
  have d3 : |x .excuse - qe| ≤ y / M + η := by
    rw [show x .excuse - qe = -((x .accept - 1 / M) + (x .mark - m)) by simp only [qe]; linarith, abs_neg]
    exact (abs_add_le _ _).trans (add_le_add d1 h2)
  set ρ := max y (max (η / m) ((y / M + η) / qe))
  have c1 := part_le (ρ := ρ) ha (x0 .accept) (by positivity) d1 (by rw [show y / M / (1 / M) = y by field_simp]; exact le_max_left _ _)
  have c2 := part_le (ρ := ρ) ha (x0 .mark) hm h2 ((le_max_left _ _).trans (le_max_right _ _))
  have c3 := part_le (ρ := ρ) ha (x0 .excuse) hq d3 ((le_max_right _ _).trans (le_max_right _ _))
  have ha0 : 0 ≤ a := by linarith
  have hqe : 0 < qe := hq
  rw [moment, tsum_verdict, t1, t2, t3, px, px, px, rpow_ofReal ha0 (x0 _) (by positivity), rpow_ofReal ha0 (x0 _) hq,
    rpow_ofReal ha0 (x0 _) hm, ← ENNReal.ofReal_add (by have := x0 .accept; positivity) (by have := x0 .excuse; positivity),
    ← ENNReal.ofReal_add (by have := x0 .accept; have := x0 .excuse; positivity) (by have := x0 .mark; positivity),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (y / M) ^ 2 / (1 / M) = y ^ 2 / M := by field_simp
  rw [e] at c1
  have s : a * (x .accept - 1 / M) + a * (x .excuse - qe) + a * (x .mark - m) = 0 := by
    simp only [qe]; linear_combination a * sum
  simp only [qe] at *
  linarith
end Rime.Constants
