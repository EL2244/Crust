import Graupel.Proof.HeadThetaCoin
import Graupel.Proof.HeadThetaWrap
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head
open Finset Complex Real
namespace Theta

theorem sum_shape {T : ℕ} (hT : 0 < T) (θ : ℝ) : ∑ b ∈ range T, (shape b : ℂ) * cis (θ * b) =
    ∑ j ∈ range 11, co gam j * (base * run natScale (cexp (-(1 / natScale - I * θ))) T j) - 1 / (2 * natScale) := by
  have e : ∀ b : ℕ, (shape b : ℂ) * cis (θ * b) =
      ∑ j ∈ range 11, co gam j * (base * (ris (natScale : ℂ) (b / natScale) j * cexp (-(1 / natScale - I * θ)) ^ b)) -
        if b = 0 then (1 / (2 * natScale) : ℂ) else 0 := by
    intro b
    have a : cexp (-(1 / natScale - I * θ)) ^ b = cexp (-(b / natScale)) * cis (θ * b) := by
      rw [← Complex.exp_nat_mul, cis, ← Complex.exp_add, ofReal_mul, ofReal_natCast]; congr 1; ring
    rw [a, shape, rising, ofReal_sub, sub_mul]
    congr 1
    · generalize natScale = N
      simp only [ris]; push_cast
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun j _ => by ring
    · by_cases h : b = 0
      · simp [h, cis]
      · simp [h]
  simp only [e, run, sum_sub_distrib, mul_sum]
  rw [sum_comm, sum_ite_eq', if_pos (mem_range.2 hT)]

theorem hat_model (k : ℕ) {y : ℂ} (h : 1 - cexp (-(1 / natScale - I * angleOf k)) ≠ 0)
    (hy : y = 1 / natScale * (1 - cexp (-(1 / natScale - I * angleOf k)))⁻¹) {p : ℝ} (hp : p = rexp (-(769 ^ 4 / natScale))) :
    hat model k = y * (ev y (data gam) - (p / (1 - p) : ℝ) * ev y (wrap gam)) - 1 / (2 * natScale) := by
  have hT : ((P4 : ℕ) : ℂ) = 769 ^ 4 := by rw [← ofReal_natCast, tt_eq]; norm_num
  have hp1 : (1 : ℂ) - p ≠ 0 := by
    have := beyond.2.1
    rw [← hp] at this
    exact_mod_cast (by linarith : (0 : ℝ) < 1 - p).ne'
  have hζ : cexp (-(1 / natScale - I * angleOf k)) ^ P4 = p := by
    have e : (P4 : ℂ) * -(1 / natScale - I * angleOf k) = (-(769 ^ 4 / natScale) : ℝ) + k * (2 * π * I) := by
      generalize natScale = N
      rw [angleOf]; push_cast; ring
    rw [← Complex.exp_nat_mul, e, Complex.exp_add, exp_nat_mul_two_pi_mul_I, mul_one, hp, ofReal_exp]
  have hb : (base : ℂ) = 1 / natScale * (1 - (p : ℂ))⁻¹ := by
    rw [base, ← hp]; generalize natScale = N; push_cast; rw [one_div, one_div, mul_inv]
  have hr := run_eq (N := natScale) (T := P4) (ofReal_ratCast _) hT h (by rwa [hζ]) hy
  rw [hζ, ← hb] at hr
  have e : hat model k = ∑ b ∈ range P4, (shape b : ℂ) * cis (angleOf k * b) := sum_congr rfl fun b hb => by
    rw [model, Int.emod_eq_of_lt (Int.natCast_nonneg b) (Int.ofNat_lt.2 (mem_range.1 hb))]
  rw [e, sum_shape (by norm_num) (angleOf k), ev_data, wrap, ev_sum, poly, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sub_left_inj.2 (sum_congr rfl fun j _ => ?_)
  rw [hr, ev_smul]; push_cast; ring

theorem transform {k : ℕ} (hk : k ≤ 1770) : ‖hat model k - zed k * poly beta (zed k)‖ ≤ 2 / 10 ^ 19 + ‖zed k‖ / 10 ^ 18 := by
  obtain ⟨d₁, d₂, d₃, -⟩ := modelData
  have hn := nat_pos
  have hn' : (natScale : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hu : ‖(1 / natScale : ℂ)‖ ≤ 1585 / 10 ^ 14 := by
    rw [norm_div, norm_one, norm_real, Real.norm_of_nonneg hn.le, nat_eq]; norm_num
  have hx : ‖(1 / natScale - I * angleOf k : ℂ)‖ ≤ 319 / 10 ^ 10 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (th_nonneg k)]
    linarith [th_le hk]
  have hx0 : (1 / natScale - I * angleOf k : ℂ) ≠ 0 := fun h => by
    have := congrArg re h
    rw [← ofReal_one, ← ofReal_div, sub_re, ofReal_re, mul_comm, re_ofReal_mul, I_re, mul_zero, sub_zero, zero_re] at this
    exact absurd this (by positivity)
  obtain ⟨h, hd⟩ := pole hx0 (by linarith)
  have hz : zed k = 1 / natScale * (1 / natScale - I * angleOf k)⁻¹ := by
    rw [zed, one_div, ← mul_inv, mul_sub, mul_inv_cancel₀ hn', ofReal_mul]; congr 2; ring
  have z1 : ‖zed k‖ ≤ 1 := norm_zed_le _
  rw [hat_model k h rfl rfl]
  have hρ := beyond.2.2
  generalize rexp (-(769 ^ 4 / natScale)) / (1 - rexp (-(769 ^ 4 / natScale))) = ρ at hρ
  generalize hy : 1 / (natScale : ℂ) * (1 - cexp (-(1 / natScale - I * angleOf k)))⁻¹ = y
  have hd' : ‖y - zed k - 1 / (2 * natScale)‖ ≤ 1585 / 10 ^ 14 * (319 / 10 ^ 10 / 11) := by
    have e : y - zed k - 1 / (2 * natScale) =
        1 / natScale * ((1 - cexp (-(1 / natScale - I * angleOf k)))⁻¹ - (1 / natScale - I * angleOf k)⁻¹ - 1 / 2) := by rw [← hy, hz]; ring
    rw [e, norm_mul]
    exact mul_le_mul hu (by linarith) (norm_nonneg _) (by norm_num)
  have hyz : ‖y - zed k‖ ≤ 8 / 10 ^ 12 := by
    have e : y - zed k = (y - zed k - 1 / (2 * natScale)) + 1 / natScale / 2 := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]; linarith
  have hy1 : ‖y‖ ≤ ‖zed k‖ + 8 / 10 ^ 12 := by linarith [norm_sub_norm_le y (zed k)]
  have y2 : ‖y‖ ≤ ((2 : ℚ) : ℝ) := by push_cast; linarith
  have a₁ := ev_le_of y2 d₁
  have a₂ := ev_le_of y2 d₂
  have a₃ := (ev_lip y2 (z := zed k) (by push_cast; linarith) _).trans
    (mul_le_mul ((Rat.cast_le (K := ℝ)).2 d₃) hyz (norm_nonneg _) (by norm_num))
  have a₄ : ‖((ρ - 39341828505 / 10 ^ 13 : ℝ) : ℂ) * ev y (wrap gam)‖ ≤ 1 / 10 ^ 9 * ((4 / 10 ^ 10 : ℚ) : ℝ) := by
    rw [norm_mul, norm_real]; exact mul_le_mul hρ a₂ (norm_nonneg _) (by norm_num)
  have e : y * (ev y (data gam) - ρ * ev y (wrap gam)) - 1 / (2 * natScale) - zed k * poly beta (zed k) =
      y * (ev y (sub (sub (data gam) (smul (39341828505 / 10 ^ 13) (wrap gam))) (data beta)) -
        ((ρ - 39341828505 / 10 ^ 13 : ℝ) : ℂ) * ev y (wrap gam)) + (y - zed k - 1 / (2 * natScale)) +
      (ev y (0 :: sub (data beta) [1]) - ev (zed k) (0 :: sub (data beta) [1])) := by
    rw [← ev_data]; simp only [ev, ev_sub, ev_smul]; push_cast; ring
  rw [e]
  refine norm_add₃_le.trans ?_
  have a₅ := mul_le_mul hy1 ((norm_sub_le _ _).trans (add_le_add a₁ a₄)) (norm_nonneg _) (by positivity)
  rw [norm_mul]
  push_cast at a₃ a₅ hd' ⊢
  linarith [norm_nonneg (zed k)]

theorem rising_near {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 555 / 100) : |rising x - 1| ≤ 2 / 1000 := by
  obtain ⟨-, -, -, d₁, d₂⟩ := modelData
  have d₁ := (Rat.cast_le (K := ℝ)).2 d₁
  have d₂ := (Rat.cast_le (K := ℝ)).2 d₂
  push_cast at d₁ d₂
  have hn : 1 / natScale ≤ 45 / 100 := by rw [nat_eq]; norm_num
  rw [rising, sum_range_succ', prod_range_zero, mul_one, add_sub_assoc]
  refine (abs_add_le _ _).trans ?_
  refine le_trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => ?_).trans d₂)) d₁) (by norm_num)
  rw [abs_mul, abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (prod_le_prod₀ (g := fun _ => 6) (fun i _ => abs_nonneg _) fun i _ => ?_).trans (by rw [prod_const, card_range])
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have := nat_pos
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), div_eq_mul_one_div]
  nlinarith

theorem small_shape {b : ℤ} (h0 : 0 ≤ b) (h1 : b < 349707832321) : |shape b| ≤ 2 / 10 ^ 11 := by
  have b0 : (0 : ℝ) ≤ b := by exact_mod_cast h0
  have b1 : (b : ℝ) ≤ 349707832321 := by exact_mod_cast h1.le
  have hn := nat_pos
  have r := abs_le.1 (rising_near (x := b / natScale) (by positivity) (by rw [div_le_iff₀ hn, nat_eq]; linarith))
  obtain ⟨p0, p1, -⟩ := beyond
  have c0 : 0 ≤ base := by rw [base]; exact div_nonneg zero_le_one (mul_nonneg hn.le (by linarith))
  have c1 : base ≤ 16 / 10 ^ 12 := by
    rw [base, div_le_iff₀ (mul_pos hn (by linarith))]
    generalize rexp (-(769 ^ 4 / natScale)) = p at p1
    rw [nat_eq]; linarith
  have e0 := Real.exp_pos (-(b / natScale))
  have e1 : rexp (-(b / natScale)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have m0 := mul_nonneg (mul_nonneg c0 e0.le) (by linarith : 0 ≤ rising (b / natScale))
  have m1 := mul_le_mul (mul_le_mul c1 e1 e0.le (by norm_num)) (by linarith : rising (b / natScale) ≤ 1002 / 1000)
    (by linarith) (by norm_num)
  have u0 : 0 ≤ 1 / (2 * natScale) := by positivity
  have u1 : 1 / (2 * natScale) ≤ 1 / 10 ^ 11 := by rw [nat_eq]; norm_num
  rw [shape, abs_le]
  split_ifs <;> constructor <;> linarith

end Theta
theorem model_ok : Model := ⟨fun _ hk => Theta.transform hk, fun a =>
  Theta.small_shape (Int.emod_nonneg a (by norm_num)) ((Int.emod_lt_of_pos a (by norm_num)).trans_eq (by norm_num))⟩
end Graupel.Proof.Head
