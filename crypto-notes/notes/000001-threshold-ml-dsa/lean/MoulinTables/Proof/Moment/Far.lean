import MoulinTables.Proof.Moment.One
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The cost far from the table -/
noncomputable section
namespace MoulinTables.Moment
open Common Finset Real MeasureTheory
open MoulinCores.Moment (sum_Icc_down)
open scoped ENNReal
variable {S : Setup} {μ : ℤ → ℝ}

/-- The weights over the Gaussian lie under 1/3, and the last one over 1/10. -/
def Setup.Edge (S : Setup) : Prop := (∀ x : ℤ, massOf S.masses S.bits x * exp (S.a₁ * x ^ 2) ≤ 1 / 3) ∧
  1 / 10 ≤ massOf S.masses S.bits S.last * exp (S.a₁ * (S.last : ℝ) ^ 2) ∧ S.last ≤ 26 ∧ 0 < massOf S.masses S.bits 0

theorem ripple_eq (m : ℝ) : S.ripple μ m = ∑ i ∈ range (2 * S.last + 1), μ (S.last - i) * exp (S.a₁ * ((S.last : ℝ) - i) ^ 2) *
    exp (-(S.a₂ * (m - S.last + i) ^ 2)) := by
  rw [Setup.ripple, sum_Icc_down]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
theorem weight_le (h : S.Near μ) (e : S.Edge) (x : ℤ) : μ x * exp (S.a₁ * x ^ 2) ≤ 0.34 := by
  have := mul_le_mul_of_nonneg_right (h.mem x).2 (exp_pos (S.a₁ * x ^ 2)).le
  linarith [e.1 x]
theorem a₂_nonneg (S : Setup) : 0 ≤ S.a₂ := by unfold Setup.a₂; positivity
/-- Beyond the last value the smoothed table lies under its last term times a geometric sum. -/
theorem ripple_le (h : S.Near μ) (e : S.Edge) {m ρ : ℝ} (hm : S.last ≤ m) (hρ : exp (-(2 * S.a₂ * (m - S.last))) ≤ ρ) (ρ1 : ρ ≤ 1 / 2) :
    S.ripple μ m ≤ (μ S.last * exp (S.a₁ * (S.last : ℝ) ^ 2) + 0.68 * ρ) * exp (-(S.a₂ * (m - S.last) ^ 2)) := by
  have a := a₂_nonneg S
  have ρ0 : 0 ≤ ρ := (exp_pos _).le.trans hρ
  rw [ripple_eq, sum_range_succ', add_mul, add_comm]
  refine add_le_add (by simp) ?_
  calc _ ≤ ∑ i ∈ range (2 * S.last), 0.34 * ρ * exp (-(S.a₂ * (m - S.last) ^ 2)) * (1 / 2) ^ i := sum_le_sum fun i _ => by
        have w := weight_le h e (S.last - (i + 1 : ℕ))
        have x : exp (-(S.a₂ * (m - S.last + (i + 1 : ℕ)) ^ 2)) ≤ exp (-(S.a₂ * (m - S.last) ^ 2)) * (ρ * (1 / 2) ^ i) := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (exp_pos _).le hρ (i + 1)).trans
            (by rw [pow_succ']; gcongr)) (exp_pos _).le)
          rw [← exp_nat_mul, ← exp_add]
          exact exp_le_exp.2 (by nlinarith [mul_nonneg a (sq_nonneg ((i + 1 : ℕ) : ℝ))])
        push_cast at w x ⊢
        exact (mul_le_mul w x (exp_pos _).le (by norm_num)).trans_eq (by ring)
    _ ≤ _ := by
        rw [← mul_sum]
        have := sum_geometric_two_le (2 * S.last)
        have p : 0 ≤ 0.34 * ρ * exp (-(S.a₂ * (m - S.last) ^ 2)) := by positivity
        nlinarith
theorem last_le_ripple (h : S.Near μ) (m : ℝ) : μ S.last * exp (S.a₁ * (S.last : ℝ) ^ 2) * exp (-(S.a₂ * (m - S.last) ^ 2)) ≤ S.ripple μ m := by
  rw [ripple_eq]
  simpa using single_le_sum (f := fun i : ℕ => μ (S.last - i) * exp (S.a₁ * ((S.last : ℝ) - i) ^ 2) * exp (-(S.a₂ * (m - S.last + i) ^ 2)))
    (fun i _ => by have := h.nonneg (S.last - i); positivity) (mem_range.2 (Nat.succ_pos (2 * S.last)))

theorem cost_far (h : S.Near μ) (e : S.Edge) {δ D m₁ ρ m : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ D) (h1 : S.last + D ≤ m₁)
    (hρ : exp (-(2 * S.a₂ * (m₁ - D - S.last))) ≤ ρ) (ρ1 : ρ ≤ 1 / 2) (hm : m₁ ≤ |m|) :
    S.cost μ δ m ≤ exp (-(S.c * m ^ 2) - S.a₂ * (|m| - S.last) ^ 2 + 512 * S.a₂ * D * (|m| - S.last) + 1792 * ρ + 5.6) := by
  have a := a₂_nonneg S
  have ρ0 : 0 ≤ ρ := (exp_pos _).le.trans hρ
  have K0 : (0 : ℝ) ≤ S.last := Nat.cast_nonneg _
  have mono {x : ℝ} (hx : m₁ - D ≤ x) : exp (-(2 * S.a₂ * (x - S.last))) ≤ ρ := le_trans (exp_le_exp.2 (by nlinarith)) hρ
  have top {ν} (hν : S.Near ν) {x : ℝ} (hx : m₁ ≤ x) : S.ripple ν x ≤ exp (-(S.a₂ * (x - S.last) ^ 2)) :=
    (ripple_le hν e (by linarith) (mono (by linarith)) ρ1).trans (mul_le_of_le_one_left (exp_pos _).le (by
      have := weight_le hν e S.last; push_cast at this; linarith))
  have R := h.pos e.2.2.2 m
  have l0 := (div_pos (h.pos e.2.2.2 (m - δ)) R).le
  have key : S.ripple μ m ≤ exp (-(S.a₂ * (|m| - S.last) ^ 2)) ∧
      S.ripple μ (m - δ) / S.ripple μ m ≤ exp (2 * S.a₂ * D * (|m| - S.last) + 7 * ρ) := by
    rcases le_total 0 m with q | q
    · rw [abs_of_nonneg q] at hm ⊢
      refine ⟨top h hm, (div_le_iff₀ R).2 ?_⟩
      have w : 0.099 ≤ μ S.last * exp (S.a₁ * (S.last : ℝ) ^ 2) := by
        have := mul_le_mul_of_nonneg_right (h.mem S.last).1 (exp_pos (S.a₁ * (S.last : ℝ) ^ 2)).le
        linarith [e.2.1]
      refine (ripple_le h e (by linarith) (mono (by linarith)) ρ1).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (last_le_ripple h m) (exp_pos _).le))
      generalize μ S.last * exp (S.a₁ * (S.last : ℝ) ^ 2) = W at w
      have x : exp (-(S.a₂ * (m - δ - S.last) ^ 2)) ≤ exp (2 * S.a₂ * D * (m - S.last)) * exp (-(S.a₂ * (m - S.last) ^ 2)) := by
        rw [← exp_add]
        exact exp_le_exp.2 (by nlinarith [mul_nonneg a (sq_nonneg δ), mul_nonneg (mul_nonneg a (sub_nonneg.2 δ1)) (show 0 ≤ m - S.last by linarith)])
      have y : W + 0.68 * ρ ≤ exp (7 * ρ) * W := by nlinarith [add_one_le_exp (7 * ρ), mul_nonneg ρ0 (sub_nonneg.2 w)]
      exact (mul_le_mul y x (exp_pos _).le (by positivity)).trans_eq (by rw [exp_add]; ring)
    · rw [abs_of_nonpos q] at hm ⊢
      refine ⟨by rw [← ripple_neg]; exact top h.neg hm, le_trans ((div_le_one R).2 (sum_le_sum fun x hx => ?_)) (one_le_exp ?_)⟩
      · have : -(S.last : ℝ) ≤ x := by exact_mod_cast (mem_Icc.1 hx).1
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by
          nlinarith [mul_nonneg a (sq_nonneg δ), mul_nonneg (mul_nonneg a δ0) (show 0 ≤ x - m by linarith)])) (h.nonneg x)
      · have : 0 ≤ 2 * S.a₂ * D * (-m - S.last) := mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
        linarith
  have y0 : 0 ≤ 2 * S.a₂ * D * (|m| - S.last) + 7 * ρ := by
    have : 0 ≤ 2 * S.a₂ * D * (|m| - S.last) := mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    linarith
  have b : bend (S.ripple μ (m - δ) / S.ripple μ m) ≤ exp 5.6 * exp (256 * (2 * S.a₂ * D * (|m| - S.last) + 7 * ρ)) := by
    have p := pow_le_pow_left₀ l0 key.2 256
    rw [← exp_nat_mul, Nat.cast_ofNat] at p
    have o := one_le_exp (mul_nonneg (show (0 : ℝ) ≤ 256 by norm_num) y0)
    have t : (256 : ℝ) ≤ exp 5.6 := le_trans (by norm_num [sum_range_succ, Nat.factorial]) (sum_le_exp_of_nonneg (by norm_num) 14)
    unfold bend; nlinarith
  calc _ ≤ exp (-(S.c * m ^ 2)) * exp (-(S.a₂ * (|m| - S.last) ^ 2)) * (exp 5.6 * exp (256 * (2 * S.a₂ * D * (|m| - S.last) + 7 * ρ))) := by
        unfold Setup.cost; gcongr; exacts [bend_nonneg l0, key.1]
    _ = _ := by rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring

/-- The two ends of the line. -/
theorem ends_le {f : ℝ → ℝ} {H m₁ B a b : ℝ} (H0 : 0 ≤ H) (h : ∀ m, m₁ ≤ |m| → f m ≤ exp (-B - (|m| - m₁))) (m0 : 0 ≤ m₁) (ha : a ≤ -m₁) (hb : m₁ + H ≤ b) :
    ∫⁻ t in Set.Iio a, ⨆ m ∈ Set.Icc (t - H) t, ENNReal.ofReal (f m) ≤ .ofReal (exp (-B)) ∧
    ∫⁻ t in Set.Ici b, ⨆ m ∈ Set.Icc (t - H) t, ENNReal.ofReal (f m) ≤ .ofReal (exp (-B)) := by
  constructor
  · refine (lintegral_mono_set Set.Iio_subset_Iic_self).trans ((setLIntegral_mono' (g := fun t => .ofReal (exp (-B - a) * exp t)) measurableSet_Iic
      fun t ht => iSup₂_le fun m hm => ENNReal.ofReal_le_ofReal ?_).trans (le_of_eq ?_))
    · have : t ≤ a := ht
      have q : |m| = -m := abs_of_nonpos (by linarith [hm.2])
      refine (h m (by linarith [hm.2])).trans ?_
      rw [← exp_add]; exact exp_le_exp.2 (by linarith [hm.2])
    · rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_Iic a).const_mul _) (.of_forall fun t => by positivity), integral_const_mul,
        integral_exp_Iic, ← exp_add]; congr 2; ring
  · rw [← setLIntegral_congr Ioi_ae_eq_Ici]
    refine (setLIntegral_mono' (g := fun t => .ofReal (exp (-B + b) * exp (-t))) measurableSet_Ioi
      fun t ht => iSup₂_le fun m hm => ENNReal.ofReal_le_ofReal ?_).trans (le_of_eq ?_)
    · have : b < t := ht
      have q : |m| = m := abs_of_nonneg (by linarith [hm.1])
      refine (h m (by linarith [hm.1])).trans ?_
      rw [← exp_add]; exact exp_le_exp.2 (by linarith [hm.1])
    · rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_neg_Ioi b).const_mul _) (.of_forall fun t => by positivity), integral_const_mul,
        integral_exp_neg_Ioi, ← exp_add]; congr 2; ring

end MoulinTables.Moment
