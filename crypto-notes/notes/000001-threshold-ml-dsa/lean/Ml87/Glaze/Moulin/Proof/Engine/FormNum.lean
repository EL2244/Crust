import Ml87.Glaze.Common.Tools.GaussTheta
import Ml87.Glaze.Moulin.Proof.Engine.FormDef
import Ml87.Glaze.Moulin.Proof.Engine.FormNormBase
-- A copy of `Moulin.Proof.Engine.FormNum`, cut to what is used here, with no constant changed.
open Common.Gauss
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {ι : Type}

def width (a : ℕ) (l : Dist) (μ : List ℝ) : ℝ := ((a / l.aim.1) ^ 2 + μ.sum)⁻¹
def cost [Fintype ι] (d : ι → ℕ) (a : ℕ) (l : Dist) (μ : List ℝ) (m : ℕ) : ℝ≥0∞ :=
  .ofReal (lossH (Fintype.card (Coord d)) m (width a l μ))
def Fit (a : ℕ) (l : Dist) (μ : List ℝ) : Prop := 0 < a ∧ l.aim.2 = 0 ∧ 0 < l.aim.1 ∧ μ.length ≤ 4 ∧
  (∀ x ∈ μ, 2 ^ (-20 : ℝ) ≤ x ∧ x ≤ 1) ∧ 15 ≤ width a l μ ∧ width a l μ ≤ 100
namespace Widths
open Moulin.Engine.Hiding.Lengths

theorem inv_le_exp {a : ℝ} (h0 : 0 ≤ a) (h : a ≤ 0.005) : (1 - a)⁻¹ ≤ Real.exp (1.01 * a) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith
theorem add_le_exp (a : ℝ) : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
theorem delta_of_sq {s k t : ℝ} (hs : 0 < s) (ht : t ≤ s ^ 2) (hk : 99 ≤ k)
    (h : (k + 1) * 0.6931471808 + 0.001 ≤ 2 * 9.8696 * t) : delta s ≤ 2 ^ (-k) := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  have h3 : 2 * 9.8696 * t ≤ 2 * Real.pi ^ 2 * s ^ 2 := by nlinarith [sq_nonneg s]
  apply delta_le_rpow hs <;> nlinarith
theorem rpow_neg_nat (n : ℕ) : (2 : ℝ) ^ (-(n : ℝ)) = 1 / 2 ^ n := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
theorem delta_small {s : ℝ} (hs : 0 < s) (h : 5.31 ≤ s ^ 2) : delta s ≤ 1 / 2 ^ 150 := by
  rw [← rpow_neg_nat]
  exact delta_of_sq hs h (by norm_num) (by norm_num)
theorem lossH_le (n m : ℕ) {v k B : ℝ} (hv : 15.6 ≤ v) (hk : 99 ≤ k)
    (h : (k + 1) * 0.6931471808 + 0.001 ≤ 2 * 9.8696 * (10.24 - 104.8576 / v)) (hB : 2 ^ (-k) ≤ B) (hB' : B ≤ 0.005) :
    lossH n m v ≤ Real.exp (n * (1.01 * B) + (n + m) * (9 / 2 ^ 150)) := by
  have h0 : 0 < v := by linarith
  have h1 : 0 < v - 3.2 ^ 2 := by linarith
  have d0 : delta √v ≤ _ := delta_small (Real.sqrt_pos.2 h0) (by rw [Real.sq_sqrt h0.le]; linarith)
  have d1 : delta 3.2 ≤ _ := delta_small (by norm_num) (by norm_num)
  have d2 : delta √(v - 3.2 ^ 2) ≤ _ := delta_small (Real.sqrt_pos.2 h1) (by rw [Real.sq_sqrt h1.le]; linarith)
  have d4 : delta 2.5 ≤ _ := delta_small (by norm_num) (by norm_num)
  have d3 : delta (3.2 * √(v - 3.2 ^ 2) / √v) ≤ B := (delta_of_sq (by positivity) (le_of_eq (by
    rw [div_pow, mul_pow, Real.sq_sqrt h0.le, Real.sq_sqrt h1.le]; field_simp; ring)) hk h).trans hB
  have d5 : (2 : ℝ) ^ (-1000 : ℝ) ≤ 1 / 2 ^ 150 := by
    rw [← rpow_neg_nat]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have p5 : (0 : ℝ) ≤ 2 ^ (-1000 : ℝ) := by positivity
  change ((1 + delta 2.5) / (1 - delta 2.5)) ^ m * (1 + 2 ^ (-1000 : ℝ)) ^ (n + m) *
    ((1 + delta √v) ^ 2 * (1 + delta 3.2) * (1 + delta √(v - 3.2 ^ 2)) /
      ((1 - delta √v) ^ 2 * (1 - delta √(v - 3.2 ^ 2)) * (1 - delta (3.2 * √(v - 3.2 ^ 2) / √v)))) ^ n ≤ _
  have p0 := delta_nonneg √v; have p1 := delta_nonneg 3.2; have p2 := delta_nonneg √(v - 3.2 ^ 2)
  have p3 := delta_nonneg (3.2 * √(v - 3.2 ^ 2) / √v); have p4 := delta_nonneg 2.5
  generalize delta √v = a0 at *; generalize delta 3.2 = a1 at *; generalize delta (3.2 * √(v - 3.2 ^ 2) / √v) = a3 at *
  generalize delta √(v - 3.2 ^ 2) = a2 at *; generalize delta 2.5 = a4 at *; generalize (2 : ℝ) ^ (-1000 : ℝ) = a5 at *
  have hε : (1 / 2 ^ 150 : ℝ) ≤ 0.005 := by norm_num
  rw [show (9 / 2 ^ 150 : ℝ) = 9 * (1 / 2 ^ 150) by ring]
  generalize (1 / 2 ^ 150 : ℝ) = ε at *
  have i0 := inv_le_exp p0 (by linarith); have i2 := inv_le_exp p2 (by linarith)
  have i3 := inv_le_exp p3 (by linarith); have i4 := inv_le_exp p4 (by linarith)
  have q0 : 0 < 1 - a0 := by linarith
  have q2 : 0 < 1 - a2 := by linarith
  have q3 : 0 < 1 - a3 := by linarith
  have q4 : 0 < 1 - a4 := by linarith
  have e1 : (1 + a4) / (1 - a4) ≤ Real.exp (7 * ε) := calc
    _ ≤ Real.exp a4 * Real.exp (1.01 * a4) := by rw [div_eq_mul_inv]; gcongr; exact add_le_exp _
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have e2 : (1 + a0) ^ 2 * (1 + a1) * (1 + a2) / ((1 - a0) ^ 2 * (1 - a2) * (1 - a3)) ≤ Real.exp (1.01 * B + 7.04 * ε) := calc
    _ ≤ Real.exp a0 ^ 2 * Real.exp a1 * Real.exp a2 *
        (Real.exp (1.01 * a0) ^ 2 * Real.exp (1.01 * a2) * Real.exp (1.01 * a3)) := by
      rw [div_eq_mul_inv, mul_inv, mul_inv, ← inv_pow]; gcongr <;> exact add_le_exp _
    _ ≤ _ := by simp only [sq, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have e3 : 1 + a5 ≤ Real.exp (1 * ε) := (add_le_exp _).trans (Real.exp_le_exp.2 (by linarith))
  calc _ ≤ Real.exp (7 * ε) ^ m * Real.exp (1 * ε) ^ (n + m) * Real.exp (1.01 * B + 7.04 * ε) ^ n := by gcongr
    _ ≤ _ := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hn : (0 : ℝ) ≤ n * ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      have hm : (0 : ℝ) ≤ m * ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      push_cast; nlinarith
theorem width_cover : width 1 .small [0.0035] = (1 / 17.64 + 0.0035)⁻¹ := by norm_num [width, Dist.aim]
theorem width_b : width 1 .small [0.0006, 0.0006, 0.0026, 0.0035] = (1 / 17.64 + 0.0073)⁻¹ := by norm_num [width, Dist.aim]
theorem width_c : width 1 .small [0.0004, 0.0035] = (1 / 17.64 + 0.0039)⁻¹ := by norm_num [width, Dist.aim]
theorem width_n : width q (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004] =
    (16476570255361 ^ 2 / (174.24 * 91446778649650969693940600) + 0.0363)⁻¹ := by
  rw [width, div_pow, aim_sq, squared_nz]; norm_num
theorem range_ok {x : ℝ} (h : 0.0001 ≤ x) (h' : x ≤ 1) : 2 ^ (-20 : ℝ) ≤ x ∧ x ≤ 1 :=
  ⟨le_trans (by rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, rpow_neg_nat]; norm_num) h, h'⟩
theorem card_const (k d : ℕ) : Fintype.card (Coord fun _ : Fin k => d) = k * (16384 / d) := by simp [Coord]
theorem card_strides : Fintype.card (Coord strides) = 43520 := by
  simp only [Coord, Fintype.card_sigma, Fintype.card_fin]; decide
theorem rpow_le {e x : ℝ} {a b : ℕ} (he : e * 10 = (a : ℝ) - 10 * b) (hx : 0 ≤ x) (h : 2 ^ a ≤ x ^ 10) : 2 ^ e ≤ x / 2 ^ b := by
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 10 ≠ 0)).1 ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, he, Real.rpow_sub (by norm_num), div_pow, ← pow_mul,
    Real.rpow_natCast, show (10 * b : ℝ) = (b * 10 : ℕ) by push_cast; ring, Real.rpow_natCast]
  gcongr
end Widths
open Moulin.Engine.Hiding.Widths

theorem fit_cover : Fit 1 .small [0.0035] := by
  refine ⟨one_pos, rfl, by norm_num [Dist.aim], by simp, fun x hx => ?_, by rw [width_cover]; norm_num, by rw [width_cover]; norm_num⟩
  simp only [List.mem_singleton] at hx
  subst hx; exact range_ok (by norm_num) (by norm_num)
theorem fit_n : Fit q (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004] := by
  refine ⟨by norm_num, rfl, ?_, by simp, fun x hx => ?_, by rw [width_n]; norm_num, by rw [width_n]; norm_num⟩
  · refine lt_of_le_of_ne (Lengths.aim_nonneg 16 9062201101803) fun h => ?_
    have := Lengths.aim_sq 16 9062201101803
    rw [← h, Lengths.squared_nz] at this
    norm_num at this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact range_ok (by norm_num) (by norm_num)
theorem fit_b : Fit 1 .small [0.0006, 0.0006, 0.0026, 0.0035] := by
  refine ⟨one_pos, rfl, by norm_num [Dist.aim], by simp, fun x hx => ?_, by rw [width_b]; norm_num, by rw [width_b]; norm_num⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact range_ok (by norm_num) (by norm_num)
theorem fit_c : Fit 1 .small [0.0004, 0.0035] := by
  refine ⟨one_pos, rfl, by norm_num [Dist.aim], by simp, fun x hx => ?_, by rw [width_c]; norm_num, by rw [width_c]; norm_num⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact range_ok (by norm_num) (by norm_num)
theorem cost_cover : cost strides 1 .small [0.0035] 43520 ≤ grow (-94) := by
  rw [cost, card_strides, width_cover]
  refine ENNReal.ofReal_le_ofReal ((lossH_le _ _ (k := (110 : ℕ)) (by norm_num) (by norm_num) (by norm_num)
    (rpow_neg_nat 110).le (by norm_num)).trans (Real.exp_le_exp.2 ?_))
  rw [show (-94 : ℝ) = -((94 : ℕ) : ℝ) by norm_num, rpow_neg_nat]; norm_num
theorem cost_three : cost (fun _ : Fin 176 => 1) q (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004] 3146008 *
    cost (fun _ : Fin 4 => 1) 1 .small [0.0006, 0.0006, 0.0026, 0.0035] 98560 *
    cost (fun _ : Fin 44 => 16) 1 .small [0.0004, 0.0035] 45312 ≤ grow (-83) := by
  rw [cost, cost, cost, card_const, card_const, card_const, width_n, width_b, width_c]
  have hn := lossH_le (176 * (16384 / 1)) 3146008 (v := (16476570255361 ^ 2 / (174.24 * 91446778649650969693940600) + 0.0363)⁻¹) (k := (128 : ℕ))
    (by norm_num) (by norm_num) (by norm_num) (rpow_neg_nat 128).le (by norm_num)
  have hb := lossH_le (4 * (16384 / 1)) 98560 (v := (1 / 17.64 + 0.0073)⁻¹) (k := 99.5) (by norm_num) (by norm_num)
    (by norm_num) (rpow_le (x := 1.415) (a := 5) (b := 100) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hc := lossH_le (44 * (16384 / 16)) 45312 (v := (1 / 17.64 + 0.0039)⁻¹) (k := (109 : ℕ))
    (by norm_num) (by norm_num) (by norm_num) (rpow_neg_nat 109).le (by norm_num)
  refine (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hn) (ENNReal.ofReal_le_ofReal hb))
    (ENNReal.ofReal_le_ofReal hc)).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [show (-83 : ℝ) = -((83 : ℕ) : ℝ) by norm_num, rpow_neg_nat]; norm_num
end Moulin.Engine.Hiding
