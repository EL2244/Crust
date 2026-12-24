import Ml87.Glaze.Game.Proof.Untested.Nonce
-- A copy of `Glaze.Game.Proof.Untested.Mean` at the constants of ML-DSA-87.
/-! # The mean of an answer -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Glaze.Game.Prem Real
open Finset hiding image dens
open scoped ENNReal
namespace Nonce
/-- Small exponential moments on both sides give a small mean. -/
theorem small_mean {β : Type} (p : PMF β) (f : β → ℝ) {s B : ℝ} (hs : 0 < s) (B0 : 0 ≤ B)
    (up : mean p (fun y => .ofReal (exp (s * f y))) ≤ .ofReal B) (down : mean p (fun y => .ofReal (exp (-s * f y))) ≤ .ofReal B) :
    ∃ m, HasSum (fun y => (p y).toReal * f y) m ∧ |m| ≤ (B - 1) / s := by
  have one : HasSum (fun y => (p y).toReal) 1 := by
    have := ENNReal.hasSum_toReal (f := p) (by simp [p.tsum_coe])
    rwa [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one] at this
  have side {t : ℝ} (h : mean p (fun y => .ofReal (exp (t * f y))) ≤ .ofReal B) :
      ∃ b, HasSum (fun y => (p y).toReal * exp (t * f y)) b ∧ b ≤ B := by
    have a := ENNReal.hasSum_toReal (f := fun y => p y * .ofReal (exp (t * f y))) (ne_top_of_le_ne_top (b := .ofReal B) ENNReal.ofReal_ne_top (by exact h))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at a
    refine ⟨_, a, ?_⟩
    have := ENNReal.toReal_le_of_le_ofReal B0 h
    rw [mean, ENNReal.tsum_toReal_eq fun y => ENNReal.mul_ne_top (p.apply_ne_top y) ENNReal.ofReal_ne_top] at this
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] using this
  obtain ⟨b, hb, l⟩ := side up
  obtain ⟨b', hb', l'⟩ := side down
  have sum : Summable fun y => (p y).toReal * f y := by
    refine .of_norm_bounded ((hb.add hb').summable.div_const s) fun y => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← mul_add, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).2 ?_) ENNReal.toReal_nonneg
    have := add_one_le_exp (s * f y); have := add_one_le_exp (-s * f y); have := exp_pos (s * f y); have := exp_pos (-s * f y)
    rcases abs_cases (f y) with e | e <;> rw [e.1] <;> linarith
  have le {t c : ℝ} (h : HasSum (fun y => (p y).toReal * exp (t * f y)) c) : t * ∑' y, (p y).toReal * f y + 1 ≤ c :=
    hasSum_le (fun y => by nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (t * f y)) (ENNReal.toReal_nonneg (a := p y))])
      ((sum.hasSum.mul_left t).add one) h
  refine ⟨_, sum.hasSum, (le_div_iff₀ hs).2 ?_⟩
  have := le hb; have := le hb'
  rcases abs_cases (∑' y, (p y).toReal * f y) with e | e <;> rw [e.1] <;> linarith
theorem summable_finite {β W : Type} [Finite W] (p : PMF β) (im : β → W) (g : W → ℝ) : Summable fun y => (p y).toReal * g (im y) := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun t => |g t|).bddAbove
  refine .of_norm_bounded ((ENNReal.summable_toReal (f := p) (by simp [p.tsum_coe])).mul_right M) fun y => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hM ⟨_, rfl⟩) ENNReal.toReal_nonneg
theorem rows_dev : ∀ ρ ∈ rows, ρ.dev₁ ^ 2 ≤ 2645000000 * ρ.T' ∧ ρ.D ^ 2 * ρ.dev₁ ^ 2 ≤ 2 ^ 53 * ρ.T' ∧ 0 < ρ.D := by decide +kernel
variable {ρ : Row} {A : Mat} (r : ρ ∈ rows) (hA : Smooth A)
include r
theorem dev_sq_eq : ρ.dev.1 ^ 2 = ρ.dev₁ ^ 2 / ρ.T' := sq_sqrt (by positivity)
theorem dev_sq_le : ρ.dev.1 ^ 2 ≤ 2645000000 := by
  rw [dev_sq_eq r, div_le_iff₀ (Nat.cast_pos.2 (rowFacts r).t.1)]
  exact_mod_cast (rows_dev ρ r).1
include hA
/-- A draw that lies below an image and a draw on its coset has the centre as its mean, in each direction. -/
theorem along_centre {p : PMF Pair} (u : Common.Vec 8 Fq → RealPair)
    (h : RatioLe (.ofReal (1 + 0.76 * 2⁻¹ ^ 67)) p (inside.bind fun t => coset ρ A (u t) t))
    (v : Common.Vec 8 Fq → Common.Vec 7 ℝ) (hv : ∀ t, ∑ i, v t i ^ 2 ≤ 1) :
    ∃ m, HasSum (fun y => (p y).toReal * ∑ i, v (image A y) i * (y.1 i - (u (image A y)).1 i)) m ∧ |m| ≤ 2⁻¹ ^ 16 := by
  have side (s : ℝ) (hs : s ^ 2 = 2⁻¹ ^ 98) : mean p (fun y => .ofReal (exp (s * ∑ i, v (image A y) i * (y.1 i - (u (image A y)).1 i)))) ≤
      .ofReal (1 + 2⁻¹ ^ 65) := by
    refine (h.mean_le _).trans ((mul_le_mul_right (mean_bind_le r hA inside u
      (G := fun t y => .ofReal (exp (s * ∑ i, v t i * (y.1 i - (u t).1 i)))) (b := E * .ofReal (1 + 2⁻¹ ^ 67)) fun t => ?_) _).trans ?_)
    · simp only [mul_sum, ← mul_assoc]
      refine (mgf r hA (u t) t fun i => s * v t i).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
      simp only [mul_pow, ← mul_sum, hs]
      have a : ρ.dev.1 ^ 2 * (2⁻¹ ^ 98 * ∑ i, v t i ^ 2) / 2 ≤ 2645000000 * (2⁻¹ ^ 98 * 1) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul (dev_sq_le r) (mul_le_mul_of_nonneg_left (hv t) (by positivity))
          (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)) two_pos.le
      exact (exp_le_exp.2 a).trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
    · rw [E, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  obtain ⟨m, a, b⟩ := small_mean p _ (s := 2⁻¹ ^ 49) (by positivity) (by positivity) (side _ (by norm_num)) (side _ (by norm_num))
  exact ⟨m, a, b.trans (by norm_num)⟩
end Nonce
open Nonce

theorem meanShows : MeanShows := by
  intro ρ r R A x κ w c hA p v hv along shift
  obtain ⟨m, a, b⟩ := along_centre r hA (fun _ => 0) (ratio r hA p w) v hv
  obtain ⟨m₀, a₀, b₀⟩ := along_centre r hA (p := feigned ρ A x c) (fun t => -shiftAt ρ x c t)
    (RatioLe.of_eq rfl (ENNReal.one_le_ofReal.2 (by norm_num))) v hv
  have s := (summable_finite (unrejected ρ A x κ w) (image A) fun t => ∑ i, v t i * (shiftAt ρ x c t).1 i).hasSum
  refine ⟨_, _, m₀, ?_, s, ?_, (congrArg _ (add_sub_cancel_right ..)).trans_le b, b₀⟩
  · convert a.add s using 2 with y
    simp only [along, shift, ← mul_add, ← sum_add_distrib, Prod.fst_zero, Pi.zero_apply, sub_zero, Pi.add_apply, real]
  · convert a₀ using 2 with y
    simp only [along, shift, Prod.fst_neg, Pi.neg_apply, sub_neg_eq_add, Pi.add_apply, real]
    rfl

end Glaze.Game.Untested.Proof
