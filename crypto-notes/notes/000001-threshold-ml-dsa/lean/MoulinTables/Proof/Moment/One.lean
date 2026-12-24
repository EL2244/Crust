import MoulinTables.Proof.Moment.Model
import MoulinCores.Proof.Moment.One

/-! # From the integral of the cost to the moment at one place -/
noncomputable section
namespace MoulinTables.Moment
open Common Common.Gauss Finset Real MeasureTheory
open MoulinCores.Moment (delta_small)
open scoped ENNReal
set_option exponentiation.threshold 1000

/-- A sum over a grid lies under the integral of the largest value within one spacing. -/
theorem grid_le (f : ℝ → ℝ≥0∞) {h H : ℝ} (h0 : 0 < h) (hH : h ≤ H) (c : ℝ) :
    .ofReal h * ∑' z : ℤ, f (h * z + c) ≤ ∫⁻ t, ⨆ m ∈ Set.Icc (t - H) t, f m := by
  have dis : Pairwise (Function.onFun Disjoint fun z : ℤ => Set.Ico (h * z + c) (h * (z + 1) + c)) := fun a b hab => by
    wlog p : a < b generalizing a b
    · exact (this _ _ hab.symm (lt_of_le_of_ne (not_lt.1 p) hab.symm)).symm
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast p
    exact Set.disjoint_left.2 fun t x y => by nlinarith [x.2, y.1]
  refine le_trans ?_ (setLIntegral_le_lintegral (⋃ z : ℤ, Set.Ico (h * z + c) (h * (z + 1) + c)) _)
  rw [lintegral_iUnion (fun _ => measurableSet_Ico) dis, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  refine le_trans (le_of_eq ?_) (setLIntegral_mono' (f := fun _ => f (h * z + c)) measurableSet_Ico fun t ht =>
    le_iSup₂_of_le (h * z + c) ⟨by linarith [ht.2], ht.1⟩ le_rfl)
  rw [setLIntegral_const, volume_Ico, mul_comm]; congr 2; ring

theorem bend_nonneg {l : ℝ} (h : 0 ≤ l) : 0 ≤ bend l := by
  have := one_add_mul_le_pow (a := l - 1) (by linarith) 256
  rw [add_sub_cancel] at this; unfold bend; push_cast at this; linarith
theorem massOf_nonneg (ms b x) : 0 ≤ massOf ms b x := by unfold massOf; positivity
theorem massOf_neg (ms b x) : massOf ms b (-x) = massOf ms b x := by simp [massOf]
variable {S : Setup} {μ : ℤ → ℝ}
theorem massOf_far {x : ℤ} (h : x ∉ Icc (-S.last : ℤ) S.last) : massOf S.masses S.bits x = 0 := by
  rw [massOf, List.getD_eq_default _ _ (by rw [mem_Icc] at h; unfold Setup.last at h; omega)]; simp
theorem Setup.Near.mem (h : S.Near μ) (x : ℤ) : massOf S.masses S.bits x * 0.99 ≤ μ x ∧ μ x ≤ massOf S.masses S.bits x * 1.01 := by
  have := abs_le.1 (h x); have m := massOf_nonneg S.masses S.bits x
  have : massOf S.masses S.bits x / 2 ^ 250 ≤ massOf S.masses S.bits x * 0.01 := by rw [div_eq_mul_inv]; gcongr; norm_num
  constructor <;> linarith
theorem Setup.Near.nonneg (h : S.Near μ) (x : ℤ) : 0 ≤ μ x := le_trans (by have := massOf_nonneg S.masses S.bits x; positivity) (h.mem x).1
theorem Setup.Near.neg (h : S.Near μ) : S.Near fun x => μ (-x) := fun x => by simpa only [massOf_neg] using h (-x)
theorem Setup.Near.pos (h : S.Near μ) (h0 : 0 < massOf S.masses S.bits 0) (m : ℝ) : 0 < S.ripple μ m :=
  sum_pos' (fun x _ => mul_nonneg (h.nonneg x) (exp_pos _).le) ⟨0, by simp, mul_pos (lt_of_lt_of_le (by positivity) (h.mem 0).1) (exp_pos _)⟩
theorem ripple_neg (m : ℝ) : S.ripple (fun x => μ (-x)) (-m) = S.ripple μ m := by
  refine sum_bij' (fun x _ => -x) (fun x _ => -x) ?_ ?_ ?_ ?_ ?_ <;> simp only [mem_Icc, neg_neg, implies_true]
  · intro x hx; omega
  · intro x hx; omega
  · intro x _; push_cast; ring_nf
theorem cost_neg (δ m : ℝ) : S.cost (fun x => μ (-x)) (-δ) (-m) = S.cost μ δ m := by
  rw [Setup.cost, Setup.cost, show -m - -δ = -(m - δ) by ring, ripple_neg, ripple_neg, neg_sq]

theorem onePlace_of {p : PMF ℤ} (hp : ∀ x, p x = .ofReal (massOf S.masses S.bits x)) (h0 : 0 < massOf S.masses S.bits 0) {v s Δ b K : ℝ}
    (hv : 0 < v) (hs : 1 ≤ s) (hΔ : 3 ≤ Δ) (a₁ : S.a₁ = 1 / (2 * v)) (a₂ : S.a₂ = (v + s) / (2 * v * s)) (c : S.c = (v + s) / (2 * v ^ 2))
    (gap : v / ((v + s) * Δ) ≤ S.gap / 2 ^ 14) (K0 : 0 ≤ K) (cover : ∀ μ, S.Near μ → ∀ n : ℕ, 1 ≤ n → n ≤ 196 →
      ∫⁻ t, S.peak μ (n / Δ) t ≤ .ofReal ((n / Δ) ^ 2 * K)) {r : ℝ} (r0 : 0 < r) (hr : r ^ 2 ≤ s * 6.283184) (hb : K * (v + s) ≤ b * (v * r * Δ ^ 2)) :
    OnePlace p v (s * Δ ^ 2) Δ b := by
  intro n o hn
  have Δ0 : 0 < Δ := by linarith
  have w : 3 ≤ √(s * Δ ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  set σ := √(s * Δ ^ 2) with hσ
  have σ2 : σ ^ 2 = s * Δ ^ 2 := sq_sqrt (by positivity)
  set θ := σ * √(2 * π) with hθ
  have θ0 : 0 < θ := mul_pos (by linarith) (by positivity)
  have tp (x : ℤ) : 0 < theta σ (Δ * x + o) := theta_pos (by linarith) _
  set μ : ℤ → ℝ := fun x => massOf S.masses S.bits x * (θ / theta σ (Δ * x + o)) with hμ
  have near : S.Near μ := fun x => by
    have t := theta_mem (a := 3) (by norm_num) w (Δ * x + o)
    have d := delta_small; have d0 := delta_nonneg 3
    have d1 : delta 3 ≤ 1 / 2 := d.trans (by norm_num)
    have e : |θ / theta σ (Δ * x + o) - 1| ≤ 2 * delta 3 := by
      rw [div_sub_one (tp x).ne', abs_div, abs_of_pos (tp x), div_le_iff₀ (tp x), abs_le]
      constructor <;> nlinarith [t.1, t.2, mul_nonneg θ0.le d0, mul_le_mul_of_nonneg_left d1 (mul_nonneg θ0.le d0)]
    rw [hμ]; simp only
    rw [← mul_sub_one, abs_mul, abs_of_nonneg (massOf_nonneg ..), div_eq_mul_one_div _ (2 ^ 250 : ℝ)]
    exact mul_le_mul_of_nonneg_left (e.trans (by linarith [show 2 * (1 / 2 ^ 255 : ℝ) ≤ 1 / 2 ^ 250 by norm_num])) (massOf_nonneg ..)
  have mean_eq (f : ℤ → ℝ) (h : ∀ x, 0 ≤ f x) : mean p (fun x => .ofReal (f x)) =
      .ofReal (∑ x ∈ Icc (-S.last : ℤ) S.last, massOf S.masses S.bits x * f x) := by
    rw [mean, tsum_eq_sum (s := Icc (-S.last : ℤ) S.last) fun x hx => by rw [hp, massOf_far hx]; simp,
      ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (massOf_nonneg ..) (h x)]
    exact sum_congr rfl fun x _ => by rw [hp, ENNReal.ofReal_mul (massOf_nonneg ..)]
  set h := v / ((v + s) * Δ) with hh
  have h0' : 0 < h := by positivity
  set T : ℤ → ℤ → ℝ := fun n z => ∑ x ∈ Icc (-S.last : ℤ) S.last, massOf S.masses S.bits x *
    (exp (ratioAt v Δ n x) * (rho σ ((z - n : ℤ) - (Δ * x + o)) / theta σ (Δ * x + o))) with hT
  have tilted (n z : ℤ) : tiltedAt p v (s * Δ ^ 2) Δ n o z = .ofReal (T n z) := by
    rw [hT, ← mean_eq _ fun x => mul_nonneg (exp_pos _).le (div_nonneg (rho_pos _ _).le (tp x).le), tiltedAt]
    simp only [← hσ, gauss_apply (show σ ≠ 0 by linarith), ENNReal.ofReal_mul (exp_pos _).le]
  have plain (z : ℤ) : plainAt p (s * Δ ^ 2) Δ o z = .ofReal (T 0 z) := by rw [← tilted]; simp [plainAt, tiltedAt, ratioAt]
  have sums (n : ℤ) : HasSum (T n) (totalAt p v Δ n) := by
    rw [totalAt, mean_eq _ fun x => (exp_pos _).le, ENNReal.toReal_ofReal (sum_nonneg fun x _ => mul_nonneg (massOf_nonneg ..) (exp_pos _).le)]
    refine hasSum_sum fun x _ => HasSum.mul_left _ ?_
    have := ((Equiv.subRight n).hasSum_iff.2 (summable_rho (show 0 < σ by linarith) (Δ * x + o)).hasSum).div_const (theta σ (Δ * x + o))
    rw [← theta, div_self (tp x).ne'] at this
    simpa using this.mul_left (exp (ratioAt v Δ n x))
  have form (n z : ℤ) : T n z = exp (-(S.c * (h * z + -(h * o)) ^ 2)) * S.ripple μ (h * z + -(h * o) - n / Δ) / θ := by
    rw [hT, Setup.ripple, mul_sum, sum_div]
    refine sum_congr rfl fun x _ => ?_
    have e : exp (ratioAt v Δ n x) * rho σ ((z - n : ℤ) - (Δ * x + o)) = exp (-(S.c * (h * z + -(h * o)) ^ 2)) *
        exp (S.a₁ * x ^ 2 - S.a₂ * (x - (h * z + -(h * o) - n / Δ)) ^ 2) := by
      rw [rho, ← exp_add, ← exp_add, σ2, a₁, a₂, c, hh, ratioAt]; congr 1; push_cast; field_simp; ring
    rw [← mul_div_assoc, e, hμ]; have := tp x; field_simp
  have one : totalAt p v Δ 0 = 1 := by simp [totalAt, ratioAt, mean]
  have pos (n z : ℤ) : 0 < T n z := by rw [form]; exact div_pos (mul_pos (exp_pos _) (near.pos h0 _)) θ0
  have term (z : ℤ) : T n z ^ (256 : ℝ) / T 0 z ^ (255 : ℝ) = T 0 z + 256 * (T n z - T 0 z) + S.cost μ (n / Δ) (h * z + -(h * o)) / θ := by
    have e : S.cost μ (n / Δ) (h * z + -(h * o)) / θ = T 0 z * bend (T n z / T 0 z) := by
      rw [form, form, Setup.cost, Int.cast_zero, zero_div, sub_zero, div_div_div_cancel_right₀ θ0.ne', mul_div_mul_left _ _ (exp_pos _).ne']; ring
    rw [e, bend, show (256 : ℝ) = (256 : ℕ) by norm_num, show (255 : ℝ) = (255 : ℕ) by norm_num, rpow_natCast, rpow_natCast, div_pow,
      show 256 = 255 + 1 from rfl, pow_succ (T 0 z)]
    have := pos 0 z; generalize T n z ^ (255 + 1) = A; generalize hB : T 0 z ^ 255 = B
    have : 0 < B := hB ▸ pow_pos this _
    field_simp; push_cast; ring
  have c0 (m : ℝ) : 0 ≤ S.cost μ (n / Δ) m := mul_nonneg (mul_pos (exp_pos _) (near.pos h0 _)).le
    (bend_nonneg (div_pos (near.pos h0 _) (near.pos h0 _)).le)
  have grid : .ofReal h * ∑' z : ℤ, ENNReal.ofReal (S.cost μ (n / Δ) (h * z + -(h * o))) ≤ .ofReal ((n / Δ) ^ 2 * K) := by
    rcases lt_trichotomy n 0 with q | rfl | q
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨n.natAbs, by omega⟩
      have := (grid_le (fun m => .ofReal (S.cost (fun x => μ (-x)) (k / Δ) m)) h0' gap (h * o)).trans
        (cover _ near.neg k (by omega) (by rw [abs_neg] at hn; exact_mod_cast (le_abs_self _).trans hn))
      rw [← (Equiv.neg ℤ).tsum_eq] at this
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by congr 2; push_cast; ring)))
      refine congrArg _ (tsum_congr fun z => congrArg _ ?_)
      rw [← cost_neg, Equiv.neg_apply]; congr 1 <;> push_cast <;> ring
    · have (m : ℝ) : S.cost μ 0 m = 0 := by rw [Setup.cost, sub_zero, div_self (near.pos h0 m).ne']; simp [bend]
      simp [this]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.natAbs, by omega⟩
      exact (grid_le (fun m => .ofReal (S.cost μ (k / Δ) m)) h0' gap _).trans
        (cover _ near k (by omega) (by exact_mod_cast (le_abs_self _).trans hn))
  have fs : ∑' z : ℤ, ENNReal.ofReal (S.cost μ (n / Δ) (h * z + -(h * o))) ≤ .ofReal ((n / Δ) ^ 2 * K / h) := by
    rw [ENNReal.ofReal_div_of_pos h0', ENNReal.le_div_iff_mul_le (.inl (by simpa using h0')) (.inl ENNReal.ofReal_ne_top), mul_comm]; exact grid
  have sm := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top fs)
  have sv := ENNReal.toReal_le_of_le_ofReal (by positivity) fs
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top] at sv
  simp only [ENNReal.toReal_ofReal (c0 _)] at sm sv
  have all := ((sums 0).add (((sums n).sub (sums 0)).mul_left 256)).add (sm.hasSum.div_const θ)
  simp only [← term] at all
  simp only [tilted, plain, ENNReal.ofReal_rpow_of_pos (pos _ _), ← ENNReal.ofReal_div_of_pos (rpow_pos_of_pos (pos _ _) _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => by have := pos n z; have := pos 0 z; positivity) all.summable, all.tsum_eq, one]
  refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
  have θ1 : r * Δ ≤ θ := by
    rw [hθ, hσ, ← sqrt_mul (by positivity)]
    exact le_sqrt_of_sq_le (by rw [mul_pow]; nlinarith [pi_gt_d6, mul_le_mul_of_nonneg_right hr (sq_nonneg Δ), mul_pos (show 0 < s by linarith) (pow_pos Δ0 2)])
  calc _ ≤ (n / Δ) ^ 2 * K / h / (r * Δ) := by gcongr
    _ = K * (v + s) / (v * r * Δ ^ 2) * n ^ 2 := by rw [hh]; field_simp
    _ ≤ _ := by gcongr; rwa [div_le_iff₀ (by positivity)]

end MoulinTables.Moment
