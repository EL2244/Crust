import Graupel.Proof.HeadThetaGeo
import Graupel.Proof.HeadThetaPoly
open Graupel.Rejection
namespace Graupel.Proof.Head.Theta
open Finset

def edge : ℕ → List ℚ
  | 0 => []
  | j + 1 => ris natUnits ((769 ^ 4 - 1) / natUnits) (j + 1) :: edge j
def wrap (cs : List ℤ) : List ℚ := sum (fun j => smul (co cs j) (edge j)) 11
def ModelData (cs target : List ℤ) (ratio : ℚ) : Prop :=
  size 2 (sub (sub (data cs) (smul ratio (wrap cs))) (data target)) ≤ 1 / 10 ^ 19 ∧ size 2 (wrap cs) ≤ 4 / 10 ^ 10 ∧
  lip 2 (0 :: sub (data target) [1]) ≤ 12 / 10 ^ 10 ∧
  |co cs 0 - 1| ≤ 1 / 1000 ∧ ∑ j ∈ range 10, |co cs (j + 1)| * 6 ^ (j + 1) ≤ 1 / 1000
def ExpData (t lo hi : ℚ) : Prop := 0 ≤ t ∧ t ≤ 15 ∧
  lo ≤ ∑ m ∈ range 30, t ^ m / m.factorial - t ^ 30 / (30 : ℕ).factorial * 2 ∧
  ∑ m ∈ range 30, t ^ m / m.factorial + t ^ 30 / (30 : ℕ).factorial * 2 ≤ hi
instance (cs target : List ℤ) (ratio : ℚ) : Decidable (ModelData cs target ratio) := by
  unfold ModelData; infer_instance
instance (t lo hi : ℚ) : Decidable (ExpData t lo hi) := by unfold ExpData; infer_instance

theorem modelData : ModelData gam beta (39341828505 / 10 ^ 13) := by decide +kernel
theorem expData : ExpData (769 ^ 4 / natUnits) (25518238 / 10 ^ 5) (25518240 / 10 ^ 5) := by decide +kernel

theorem exp_between {t lo hi : ℚ} (h : ExpData t lo hi) : lo ≤ Real.exp t ∧ Real.exp t ≤ hi := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have h0 : (0 : ℝ) ≤ t := by exact_mod_cast h0
  have h1 : (t : ℝ) ≤ 15 := by exact_mod_cast h1
  have h2 := (Rat.cast_le (K := ℝ)).2 h2
  have h3 := (Rat.cast_le (K := ℝ)).2 h3
  have hn : ‖((t : ℝ) : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg h0]
  have b := Complex.exp_bound' (x := ((t : ℝ) : ℂ)) (n := 30) (by rw [hn]; push_cast; linarith)
  have e : Complex.exp (t : ℝ) - ∑ m ∈ range 30, ((t : ℝ) : ℂ) ^ m / m.factorial =
      ((Real.exp t - ∑ m ∈ range 30, (t : ℝ) ^ m / m.factorial : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_exp]
  rw [e, hn, Complex.norm_real, Real.norm_eq_abs, abs_le] at b
  simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat] at h2 h3
  constructor <;> linarith [b.1, b.2]

theorem exp_period : 25518238 / 10 ^ 5 ≤ Real.exp (769 ^ 4 / natScale) ∧
    Real.exp (769 ^ 4 / natScale) ≤ 25518240 / 10 ^ 5 := by
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using exp_between expData

theorem beyond : let p := Real.exp (-(769 ^ 4 / natScale))
    0 < p ∧ p ≤ 4 / 1000 ∧ |p / (1 - p) - 39341828505 / 10 ^ 13| ≤ 1 / 10 ^ 9 := by
  obtain ⟨a, b⟩ := exp_period
  rw [Real.exp_neg]
  generalize Real.exp (769 ^ 4 / natScale) = E at a b
  have h0 : 0 < E - 1 := by linarith
  have h1 : 0 < E := by linarith
  have e : E⁻¹ / (1 - E⁻¹) = 1 / (E - 1) := by field_simp
  refine ⟨by positivity, by rw [inv_le_comm₀ h1 (by norm_num)]; linarith, ?_⟩
  rw [e, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ h0, div_le_iff₀ h0]
  constructor <;> linarith

theorem run_eq {N ζ y : ℂ} {T : ℕ} (hN : N = natUnits) (hT : (T : ℂ) = 769 ^ 4) (hζ : 1 - ζ ≠ 0) (hp : 1 - ζ ^ T ≠ 0)
    (hy : y = 1 / N * (1 - ζ)⁻¹) : ∀ j : ℕ,
    1 / N * (1 - ζ ^ T)⁻¹ * run N ζ T j = y ^ (j + 1) - ζ ^ T * (1 - ζ ^ T)⁻¹ * y * ev y (edge j)
  | 0 => by
    rw [eq_inv_mul_iff_mul_eq₀ hζ |>.2 (run_zero N ζ T), edge, ev, hy]
    linear_combination 1 / N * (1 - ζ)⁻¹ * inv_mul_cancel₀ hp
  | j + 1 => by
    have ih := run_eq hN hT hζ hp hy j
    have e : ((ris natUnits ((769 ^ 4 - 1) / natUnits) (j + 1) : ℚ) : ℂ) = ris N ((T - 1) / N) (j + 1) := by
      simp only [ris, hT, hN]; push_cast; rfl
    rw [eq_inv_mul_iff_mul_eq₀ hζ |>.2 (run_succ N ζ j T), edge, ev, e]
    subst hy
    linear_combination 1 / N * (1 - ζ)⁻¹ * ih
end Graupel.Proof.Head.Theta
