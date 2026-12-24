import Common.Tools.GaussTheta
import Graupel.Proof.Games.Wit.Defs
open Common Common.Gauss

noncomputable section
namespace Graupel.Proof.Games.Wit
open Classical Finset Real
open scoped ENNReal
variable {α β : Type}

theorem each_prod : ∀ (n : ℕ) (p : Fin n → PMF α) (g : Fin n → α → ℝ≥0∞),
    mean (each n p) (fun v => ∏ i, g i (v i)) = ∏ i, mean (p i) (g i)
  | 0, p, g => by simp [each]
  | n + 1, p, g => by
    simp only [each, mean_bind', mean_pure', Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [mean_mul, each_prod n (fun i => p i.succ) fun i => g i.succ]
    simp only [mul_comm (g 0 _), mean_mul]
    rw [mul_comm]

theorem markov (p : PMF α) {E : α → Prop} {g : α → ℝ≥0∞} (h : ∀ a, E a → 1 ≤ g a) : prob p E ≤ mean p g :=
  mean_mono p fun a _ => by
    by_cases e : E a
    · simpa [ind, e] using h a e
    · simp [ind, e]

theorem prob_exists {ι : Type} [Fintype ι] (p : PMF α) (E : ι → α → Prop) {c : ℝ≥0∞} (h : ∀ i, prob p (E i) ≤ c) :
    prob p (fun a => ∃ i, E i a) ≤ Fintype.card ι * c := by
  calc _ ≤ mean p fun a => ∑ i, ind (E i a) := markov p fun a ⟨i, hi⟩ => by
        refine le_trans ?_ (single_le_sum (f := fun i => ind (E i a)) (fun _ _ => zero_le) (mem_univ i))
        simp [ind, hi]
    _ = ∑ i, prob p (E i) := mean_sum _ _ _
    _ ≤ ∑ _i : ι, c := sum_le_sum fun i _ => h i
    _ = _ := by simp

theorem outer_eq (p : PMF α) (E : α → Prop) : p.toOuterMeasure {x | E x} = prob p E := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  by_cases e : E a <;> simp [Set.indicator, ind, e]

def κ : ℝ := 1 + 1 / 10 ^ 9

theorem theta_ratio {s s' : ℝ} (hs : 2 ≤ s) (hs' : 2 ≤ s') (u u' : ℝ) : theta s' u' / theta s u ≤ κ * (s' / s) := by
  have hd : delta 2 ≤ 1 / 10 ^ 10 := delta_two_le.trans <| by
    calc (2 : ℝ) ^ (-(112.9 : ℝ)) ≤ 2 ^ (-(40 : ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 1 / 2 ^ 40 := by rw [rpow_neg (by norm_num), one_div]; norm_num
      _ ≤ _ := by norm_num
  have h0 := delta_nonneg 2
  have h1 := (theta_mem (by norm_num : (0 : ℝ) < 2) hs u).1
  have h2 := (theta_mem (by norm_num : (0 : ℝ) < 2) hs' u').2
  have hp : 0 < √(2 * π) := by positivity
  have ht := theta_pos (by linarith : 0 < s) u
  rw [div_le_iff₀ ht]
  have hk : 1 + delta 2 ≤ κ * (1 - delta 2) := by unfold κ; nlinarith
  calc theta s' u' ≤ s' * √(2 * π) * (1 + delta 2) := h2
    _ ≤ s' * √(2 * π) * (κ * (1 - delta 2)) := by gcongr
    _ = κ * (s' / s) * (s * √(2 * π) * (1 - delta 2)) := by field_simp
    _ ≤ _ := by unfold κ; gcongr

theorem κ_pos : 0 < κ := by unfold κ; norm_num

theorem mean_tilt {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (u c : ℝ) (hc : 0 ≤ c) (f : ℤ → ℝ)
    (h : ∀ x : ℤ, rho s x * f x = c * rho s' (x - u)) :
    mean (gauss s) (fun x => .ofReal (f x)) = .ofReal (c * (theta s' u / theta s 0)) := by
  have ht := theta_pos hs 0
  have e : ∀ x : ℤ, gauss s 0 x * ENNReal.ofReal (f x) = .ofReal (c / theta s 0 * rho s' (x - u)) := fun x => by
    rw [gauss_apply hs.ne', ← ENNReal.ofReal_mul (div_nonneg (rho_pos _ _).le ht.le), sub_zero]
    congr 1
    rw [div_mul_eq_mul_div, h x]; ring
  unfold mean
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (div_nonneg hc ht.le) (rho_pos _ _).le)
    ((summable_rho hs' u).mul_left _), tsum_mul_left]
  congr 1
  unfold theta; ring

theorem mgf_eq {s : ℝ} (hs : 0 < s) (l : ℝ) : mean (gauss s) (fun x => .ofReal (exp (l * x))) =
    .ofReal (exp (l ^ 2 * s ^ 2 / 2) * (theta s (l * s ^ 2) / theta s 0)) :=
  mean_tilt hs hs _ _ (exp_pos _).le _ fun x => by
    unfold rho; rw [← exp_add, ← exp_add]; congr 1; field_simp; ring

theorem gauss_sub {s : ℝ} (hs : 2 ≤ s) : Sub (gauss s) (fun x => (x : ℝ)) κ (s ^ 2) := fun l => by
  rw [mgf_eq (by linarith), mul_comm κ]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  simpa [div_self (by linarith : s ≠ 0)] using theta_ratio hs hs 0 (l * s ^ 2)

end Graupel.Proof.Games.Wit
