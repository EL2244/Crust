import Ml87.Glaze.Common.Tools.GaussVec
import Ml87.Glaze.Common.Tools.Norm
-- A copy of `Common.Tools.GaussTail`, cut to what is used here, with no constant changed.
/-! # Tails of discrete Gaussians -/
noncomputable section
open Real Finset
open scoped ENNReal
namespace Common.Gauss
variable {m : ℕ}

/-- A mean of a function `exp ∘ f` under `gauss`, when the weights combine into a Gaussian of another width and centre. -/
lemma mean_exp_eq {s s' : ℝ} (hs : s ≠ 0) (hs' : s' ≠ 0) (u u' c : ℝ) (f : ℤ → ℝ)
    (h : ∀ x : ℤ, -((x : ℝ) - u) ^ 2 / (2 * s ^ 2) + f x = c + -((x : ℝ) - u') ^ 2 / (2 * s' ^ 2)) :
    mean (gauss s u) (fun x => .ofReal (exp (f x))) = .ofReal (exp c * theta s' u' / theta s u) := by
  have ht := theta_pos' hs u
  have e : ∀ x : ℤ, gauss s u x * .ofReal (exp (f x)) = .ofReal (exp c / theta s u * rho s' (x - u')) := fun x => by
    rw [gauss_apply hs, ← ENNReal.ofReal_mul (div_nonneg (rho_pos _ _).le ht.le), rho, rho, div_mul_eq_mul_div,
      div_mul_eq_mul_div, ← exp_add, ← exp_add, h]
  simp only [mean, e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (by positivity) (rho_pos _ _).le)
    ((summable_rho' hs' u').mul_left _), tsum_mul_left, div_mul_eq_mul_div]
  rfl

/-- The moment generating function, exactly. -/
theorem mgf_eq {s : ℝ} (hs : s ≠ 0) (u l : ℝ) : mean (gauss s u) (fun x => .ofReal (exp (l * (x - u)))) =
    .ofReal (exp (l ^ 2 * s ^ 2 / 2) * theta s (u + l * s ^ 2) / theta s u) :=
  mean_exp_eq hs hs u _ _ _ fun x => by field_simp; ring

/-- At centre 0 the moment generating function is at most that of the continuous Gaussian. -/
theorem mgf_le {s : ℝ} (hs : s ≠ 0) (l : ℝ) :
    mean (gauss s) (fun x => .ofReal (exp (l * x))) ≤ .ofReal (exp (l ^ 2 * s ^ 2 / 2)) := by
  have h := mgf_eq hs 0 l
  simp only [sub_zero, zero_add] at h
  rw [h]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (theta_pos' hs 0), ← theta_abs s, ← theta_abs s]
  exact mul_le_mul_of_nonneg_left (theta_le_zero (abs_pos.2 hs) _) (exp_pos _).le

/-- At any centre it costs the factor `(1 + δ)/(1 - δ)`. -/
theorem mgf_le_centre {a s : ℝ} (ha : 1 ≤ a) (has : a ≤ s) (u l : ℝ) :
    mean (gauss s u) (fun x => .ofReal (exp (l * (x - u)))) ≤
      .ofReal ((1 + delta a) / (1 - delta a) * exp (l ^ 2 * s ^ 2 / 2)) := by
  rw [mgf_eq (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right (theta_div_le ha has _ _) (exp_pos _).le

/-- Chernoff's bound from a bound on a generating function. -/
theorem chernoff {α : Type} (p : PMF α) (f : α → ℝ) {l T K : ℝ} (hl : 0 ≤ l)
    (h : mean p (fun x => .ofReal (exp (l * f x))) ≤ .ofReal (exp K)) :
    mean p (fun x => ind (T ≤ f x)) ≤ .ofReal (exp (K - l * T)) := by
  calc _ ≤ mean p fun x => .ofReal (exp (-(l * T))) * .ofReal (exp (l * f x)) := mean_mono p fun x _ => by
        by_cases hx : T ≤ f x
        · rw [ind_pos hx, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ENNReal.one_le_ofReal]
          exact one_le_exp (by nlinarith)
        · rw [ind_neg hx]; exact zero_le
    _ ≤ .ofReal (exp (-(l * T))) * .ofReal (exp K) := by rw [mean_mul]; gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring

/-- One coordinate: `P[|x| ≥ T] ≤ 2 exp(-T²/(2s²))`. -/
theorem tail_abs {s T : ℝ} (hs : s ≠ 0) (hT : 0 ≤ T) :
    mean (gauss s) (fun x => ind (T ≤ |(x : ℝ)|)) ≤ .ofReal (2 * exp (-T ^ 2 / (2 * s ^ 2))) := by
  have one : ∀ e : ℝ, e ^ 2 = 1 → mean (gauss s) (fun x => ind (T ≤ e * x)) ≤ .ofReal (exp (-T ^ 2 / (2 * s ^ 2))) :=
    fun e he => by
      have h := mgf_le hs (T / s ^ 2 * e)
      simp only [mul_assoc] at h
      refine (chernoff _ (fun x : ℤ => e * x) (by positivity) h).trans_eq ?_
      congr 2; rw [mul_pow, he]; field_simp; ring
  rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (mean_ind_mono _ fun x _ hx => ?_)
    ((mean_ind_or_le _ _ _).trans (add_le_add (one 1 (by norm_num)) (one (-1) (by norm_num))))
  simpa using le_abs.1 hx

/-- One coordinate of independent draws has its own distribution. -/
theorem mean_each_coord {α : Type} (p : Fin m → PMF α) (i : Fin m) (g : α → ℝ≥0∞) :
    mean (each m p) (fun x => g (x i)) = mean (p i) g := by
  rw [mean_each_update p i]; simp

/-- The infinity norm: `P[‖x‖∞ > b] ≤ 2 m exp(-(b + 1)²/(2s²))`. -/
theorem size_tail {s : ℝ} (hs : s ≠ 0) (b : ℕ) :
    mean (each m fun _ => gauss s) (fun x => ind (b < size x)) ≤
      .ofReal (2 * m * exp (-((b : ℝ) + 1) ^ 2 / (2 * s ^ 2))) := by
  have h1 : mean (each m fun _ => gauss s) (fun x => ind (b < size x)) ≤
      mean (each m fun _ => gauss s) fun x => ind (∃ i ∈ (univ : Finset (Fin m)), (b : ℝ) + 1 ≤ |(x i : ℝ)|) := by
    refine mean_ind_mono _ fun x _ hx => ?_
    obtain ⟨i, hi⟩ := not_forall.1 (mt size_le_iff.2 (not_le.2 hx))
    refine ⟨i, mem_univ i, ?_⟩
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast not_le.1 hi
  have h2 : ∀ i : Fin m, mean (each m fun _ => gauss s) (fun x => ind ((b : ℝ) + 1 ≤ |(x i : ℝ)|)) ≤
      .ofReal (2 * exp (-((b : ℝ) + 1) ^ 2 / (2 * s ^ 2))) := fun i => by
    rw [mean_each_coord _ i fun y : ℤ => ind ((b : ℝ) + 1 ≤ |(y : ℝ)|)]
    exact tail_abs hs (by positivity)
  refine (h1.trans ((mean_ind_exists_le _ _ _).trans (sum_le_sum fun i _ => h2 i))).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  congr 1; ring

end Common.Gauss
