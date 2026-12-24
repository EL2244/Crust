import Glaze.Game.Proof.Line.Dither
/-! # Tilted scores, and the sum of the honest scores -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open scoped ENNReal
namespace Dither

theorem mean_near {B g : ℝ} {s q : ℤ} (B0 : 0 ≤ B) (B1 : B ≤ 1) (hs : |(s : ℝ)| ≤ 100) (hq : |q / 2 ^ 640 - g| ≤ 2 / 2 ^ 640) (hg : |g| ≤ 64) :
    |(s - 1 / 2) * B ^ 2 + B * g| ≤ 2 ^ 10 ∧
    |(((2 * s - 1) * fix 640 (B ^ 2 / 2) + fix 640 B * q / 2 ^ 640 : ℤ) : ℝ) / 2 ^ 640 - ((s - 1 / 2) * B ^ 2 + B * g)| ≤ 2⁻¹ ^ 560 := by
  have s1 : |2 * (s : ℝ) - 1| ≤ 201 := by rw [abs_le] at *; constructor <;> linarith [hs.1, hs.2]
  have p1 : |(2 * (s : ℝ) - 1) * B ^ 2| ≤ 201 * 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg B)]; gcongr; exact pow_le_one₀ B0 B1
  have p2 : |B * g| ≤ 1 * 64 := by rw [abs_mul, abs_of_nonneg B0]; gcongr
  refine ⟨by rw [abs_le] at p1 p2 ⊢; constructor <;> linarith [p1.1, p1.2, p2.1, p2.2], ?_⟩
  have f := fix_near 640 B
  have f' := fix_near 640 (B ^ 2 / 2)
  have c := quot_close (fix 640 B * q) 640 640
  rw [Int.cast_mul, show (fix 640 B : ℝ) * q / 2 ^ 640 / 2 ^ 640 = fix 640 B / 2 ^ 640 * (q / 2 ^ 640) by ring] at c
  rw [Int.cast_add, add_div, Int.cast_mul, mul_div_assoc, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  generalize ((fix 640 B * q / 2 ^ 640 : ℤ) : ℝ) / 2 ^ 640 = w at *
  generalize (fix 640 B : ℝ) / 2 ^ 640 = x at *
  generalize (fix 640 (B ^ 2 / 2) : ℝ) / 2 ^ 640 = y at *
  generalize (q : ℝ) / 2 ^ 640 = z at *
  have z1 : |z| ≤ 65 := by rw [abs_le] at hq hg ⊢; constructor <;> linarith [hq.1, hq.2, hg.1, hg.2]
  have t1 : |(2 * (s : ℝ) - 1) * (y - B ^ 2 / 2)| ≤ 201 * 2⁻¹ ^ 640 := by rw [abs_mul]; gcongr
  have t2 : |(x - B) * z| ≤ 2⁻¹ ^ 640 * 65 := by rw [abs_mul]; gcongr
  have t3 : |B * (z - g)| ≤ 1 * (2 / 2 ^ 640) := by rw [abs_mul, abs_of_nonneg B0]; gcongr
  rw [abs_le] at c t1 t2 t3 ⊢
  constructor <;> linarith [c.1, c.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]
theorem toll_near {θ : ℝ} {θ' s : ℤ} (hs : |(s : ℝ)| ≤ 100) (b : |θ| ≤ 2 ^ 10) (h : |θ' / 2 ^ 640 - θ| ≤ 2⁻¹ ^ 560) (n : ℤ) :
    |((|s| * fix 640 0.0012 - s * (n * fix 700 unit / 2 ^ 60 - θ') : ℤ) : ℝ) / 2 ^ 640 - (|(s : ℝ)| * 0.0012 - s * (n * unit - θ))| ≤
      2⁻¹ ^ 500 * (1 + |(|(s : ℝ)| * 0.0012 - s * (n * unit - θ))|) := by
  have f := fix_near 640 0.0012
  have f' := fix_near 700 unit
  have c := quot_close (n * fix 700 unit) 60 640
  have un := Qty.unit_mem.1
  rw [Int.cast_mul, show (n : ℝ) * fix 700 unit / 2 ^ 60 / 2 ^ 640 = n * (fix 700 unit / 2 ^ 700) by ring] at c
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_abs, sub_div, mul_div_assoc, mul_div_assoc, sub_div]
  generalize ((n * fix 700 unit / 2 ^ 60 : ℤ) : ℝ) / 2 ^ 640 = w at *
  generalize (fix 640 0.0012 : ℝ) / 2 ^ 640 = x at *
  generalize (fix 700 unit : ℝ) / 2 ^ 700 = y at *
  generalize (θ' : ℝ) / 2 ^ 640 = a at *
  generalize (s : ℝ) = t at *
  generalize (n : ℝ) = m at *
  have t1 : |(|t| * (x - 0.0012))| ≤ 100 * 2⁻¹ ^ 640 := by rw [abs_mul, abs_abs]; gcongr
  have t2 : |t * (w - m * y)| ≤ 100 * 2⁻¹ ^ 640 := by rw [abs_mul]; gcongr
  have t3 : |t * (a - θ)| ≤ 100 * 2⁻¹ ^ 560 := by rw [abs_mul]; gcongr
  have t4 : |t * m * (y - unit)| ≤ |t * m| * 2⁻¹ ^ 700 := by rw [abs_mul]; gcongr
  have t5 : |t * θ| ≤ 100 * 2 ^ 10 := by rw [abs_mul]; gcongr
  have t6 := mul_le_mul_of_nonneg_left un (abs_nonneg (t * m))
  have t7 : |t * m| * unit ≤ |(|t| * 0.0012 - t * (m * unit - θ))| + 2 ^ 17 := by
    rw [← abs_of_pos Qty.unit_pos, ← abs_mul, abs_of_pos Qty.unit_pos, abs_le]
    have := le_abs_self (|t| * 0.0012 - t * (m * unit - θ))
    have := neg_abs_le (|t| * 0.0012 - t * (m * unit - θ))
    have := abs_nonneg t
    rw [abs_le] at t5
    constructor <;> linarith [t5.1, t5.2]
  have := abs_nonneg (|t| * 0.0012 - t * (m * unit - θ))
  generalize |(|t| * 0.0012 - t * (m * unit - θ))| = Y at *
  generalize |t * m| = W at *
  rw [abs_le] at t1 t2 t3 t4 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]
theorem tilt_small : ∀ ρ ∈ rows, tilt ρ ≤ 100 := by decide +kernel
theorem seven {h : ℕ} (hh : h ≤ 7) {e : Fin h → ℝ≥0∞} (he : ∀ i, e i ≤ 2⁻¹ ^ 248) : ∑ i, e i ≤ 2⁻¹ ^ 240 := by
  refine (sum_le_card_nsmul _ _ _ fun i _ => he i).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Cos.halves, Cos.halves, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have : (h : ℝ) ≤ 7 := by exact_mod_cast hh
  exact ENNReal.ofReal_le_ofReal (by linarith)
end Dither
open Dither

theorem leaningNear (hn : NormalNear) : LeaningNear := fun ρ row s hs => by
  obtain ⟨B0, B1⟩ := (Prem.rowFacts row).B
  have hs' : |(s : ℝ)| ≤ 100 := by exact_mod_cast hs
  have law : gaussianReal ((s - 1 / 2) * ρ.B ^ 2) (ρ.B ^ 2).toNNReal = (gaussianReal 0 1).map fun g => (s - 1 / 2) * ρ.B ^ 2 + ρ.B * g := by
    rw [show (fun g => (s - 1 / 2) * ρ.B ^ 2 + ρ.B * g) = ((s - 1 / 2) * ρ.B ^ 2 + ·) ∘ (ρ.B * ·) from rfl, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_add, mul_zero, zero_add, mul_one, Real.toNNReal_of_nonneg (sq_nonneg _)]
  have sh : Shadows (normalBy.map fun g => (2 * s - 1) * fix 640 (ρ.B ^ 2 / 2) + fix 640 ρ.B * short g / 2 ^ 640)
      (gaussianReal ((s - 1 / 2) * ρ.B ^ 2) (ρ.B ^ 2).toNNReal) (fun (θ' : ℤ) θ => |θ| ≤ 2 ^ 10 ∧ |θ' / 2 ^ 640 - θ| ≤ 2⁻¹ ^ 560) (2⁻¹ ^ 500) := by
    rw [law]
    exact .map (by fun_prop) (hn.mono (fun b _ g h => mean_near (B := ρ.B) (by linarith) (by linarith) hs' (Cos.short_near h.1) h.2) le_rfl)
  have main := sh.mix (k := fun θ => (dithered θ).bind fun n => keep (|(s : ℝ)| * 0.0012 - s * (n * unit - θ)) n) (η := 2⁻¹ ^ 250 + 2⁻¹ ^ 480)
    (k' := fun θ => (ditherBy θ).bind fun n => keepBy (|s| * fix 640 0.0012 - s * (n * fix 700 unit / 2 ^ 60 - θ)) n) (fun c => by
      simp only [← mean_ind_eq _ c, mean_bind, Scores.mean_keep]
      exact JointTest.Proof.measurable_mean Prem.measurable_dither fun n => by fun_prop)
    fun θ' θ h => (excess_bind_le_add _ _ fun n _ => keep_near (toll_near hs' h.1 h.2 n) n).trans (add_le_add_left (ditherNear _ _ h.1 h.2) _)
  rw [PMF.bind_map] at main
  refine le_trans main ?_
  simp only [Cos.halves]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem scoresNear (hn : NormalNear) (hf : FreeNear) : ScoresNear := fun ρ row h hh j => by
  have t : (tilt ρ : ℤ) ≤ 100 := by exact_mod_cast tilt_small ρ row
  have added (s : ℤ) (hs : |s| ≤ 100) := (excess_map _ _ (Option.map (∑ i, · i))).trans
    ((every_near (fun _ : Fin h => leaning ρ s) fun _ => leaningBy ρ s).trans (seven hh fun _ => leaningNear hn ρ row s hs))
  fin_cases j
  · exact added (tilt ρ) (abs_le.2 ⟨by omega, t⟩)
  · have := added (-tilt ρ) (abs_le.2 ⟨by omega, by omega⟩)
    rw [Int.cast_neg] at this
    exact this
  · refine (excess_bind_right _ _ _).trans (mean_le _ fun i _ => (excess_bind_left _ _ _).trans ((excess_each _ _ _).trans (seven hh fun j => ?_)))
    have := hf ρ row (decide ((j : ℤ) = i))
    simpa only [decide_eq_true_eq] using this

end Glaze.Game.Line
