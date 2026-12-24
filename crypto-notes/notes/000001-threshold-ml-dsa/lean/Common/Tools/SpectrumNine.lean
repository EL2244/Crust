import Common.Tools.SpectrumEnergy
import Common.Tools.GaussTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Values that are uniform on `[-4, 4]`, against Gaussians

Such a value is a sum `a + 3 b` of two values on `{-1, 0, 1}`. It has the tilt bound at small tilts (`tiltAt_nine`). Under a convex
quadratic exponent it is no wider than a Gaussian of its variance (`nine_le`), and such swaps multiply along a product (`swap_all`). -/
noncomputable section
namespace Common.Spectrum
open Classical Finset Real Function Common.Subgaussian
open scoped ENNReal Nat

theorem three_point {p : ℝ} (hp : 1 / 3 ≤ p) (t : ℝ) : 1 - p + p * cosh t ≤ exp (p * t ^ 2 / 2) := by
  have key : ∀ n : ℕ, p * (2 ^ (n + 1) * (n + 1)!) ≤ p ^ (n + 1) * (2 * (n + 1))! := fun n => by
    induction n with
    | zero => norm_num [Nat.factorial]
    | succ n ih =>
      rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 by ring, Nat.factorial_succ (n + 1), Nat.factorial_succ (_ + 1),
        Nat.factorial_succ (2 * (n + 1)), pow_succ _ (n + 1), pow_succ p (n + 1)]
      push_cast
      have a : (1 : ℝ) ≤ p * (2 * (n + 1) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have := mul_le_mul ih a zero_le_one (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 * (n + 1 + 1) by positivity)]
  have h1 := (hasSum_ite_eq 0 (1 - p)).add (t.hasSum_cosh.mul_left p)
  have h2 := NormedSpace.expSeries_div_hasSum_exp (p * t ^ 2 / 2)
  rw [← Real.exp_eq_exp_ℝ] at h2
  refine hasSum_le (fun n => ?_) h1 h2
  rcases n with _ | n
  · simp
  · rw [if_neg n.succ_ne_zero, zero_add, div_pow, mul_pow, pow_mul, ← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (key n) (show 0 ≤ (t ^ 2) ^ (n + 1) by positivity)]

theorem mean_interval (lo : ℤ) (w : ℕ) (g : ℤ → ℝ≥0∞) :
    mean (interval lo w) g = ((w + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ v : Fin (w + 1), g (lo + v.val) := by
  rw [interval, mean_map', mean, tsum_fintype, mul_sum]; simp [unif]

theorem tiltAt_trit {w μ m : ℝ} (h0 : 0 ≤ μ) (h1 : μ * w ^ 2 ≤ m) (h2 : m ≤ 1 / 10) :
    TiltAt (interval (-1) 2) (fun z => w * z) (w ^ 2 * (2 / (3 * (1 - m)))) μ (.ofReal (exp (m ^ 2 / 2))) := fun u => by
  set x := μ * w ^ 2 with hx
  have x0 : 0 ≤ x := by positivity
  have r0 := exp_pos (-x)
  have r1 : exp (-x) * (1 + x) ≤ 1 := by rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]; linarith [add_one_le_exp x]
  have r2 : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
  have r3 : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [quadratic_le_exp_of_nonneg x0, mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg x0)
      (show 0 ≤ 1 - x + x ^ 2 / 2 by nlinarith), sq_nonneg (x ^ 2)]
  have left : mean (interval (-1) 2) (fun z => .ofReal (exp (-μ * (w * z) ^ 2 + u * (w * z)))) =
      .ofReal ((1 + 2 * exp (-x) * cosh (u * w)) / 3) := by
    rw [mean_interval, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num), cosh_eq]
    refine congrArg _ ?_
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hx]
    norm_num [exp_add, mul_pow]
    ring_nf
  rw [left, ← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  generalize exp (-x) = r at *
  set v := 2 / (3 * (1 - m)) with hv
  have m0 : 0 < 1 - m := by linarith
  have v0 : 0 < v := by positivity
  have D : 1 + 2 * μ * (w ^ 2 * v) = 1 + 2 * x * v := by rw [hx]; ring
  have D0 : 0 < 1 + 2 * x * v := by positivity
  have a := three_point (p := 2 * r / (1 + 2 * r)) (by rw [le_div_iff₀ (by positivity)]; linarith) (u * w)
  have b : 2 * r / (1 + 2 * r) ≤ v / (1 + 2 * x * v) := by
    rw [div_le_div_iff₀ (by positivity) D0, hv, ← sub_nonneg, show 2 / (3 * (1 - m)) * (1 + 2 * r) - 2 * r * (1 + 2 * x * (2 / (3 * (1 - m)))) =
      2 * (1 + 2 * r - 3 * r * (1 - m) - 4 * r * x) / (3 * (1 - m)) by field_simp; ring]
    exact div_nonneg (by nlinarith [mul_le_mul_of_nonneg_left h1 r0.le]) (by positivity)
  have c : (1 + 2 * r) / 3 * √(1 + 2 * x * v) ≤ exp (m ^ 2 / 2) := by
    refine le_trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2 (add_one_le_exp _)
    have v1 : v ≤ 2 / 3 * (1 + 1.12 * m) := by rw [hv, div_le_iff₀ (by positivity)]; nlinarith
    have A : ((1 + 2 * r) / 3) ^ 2 ≤ 1 - 4 / 3 * x + 10 / 9 * x ^ 2 :=
      (pow_le_pow_left₀ (by positivity) (show _ ≤ 1 - 2 / 3 * x + x ^ 2 / 3 by linarith) 2).trans (by
        nlinarith [mul_nonneg (pow_nonneg x0 3) (show 0 ≤ 4 - x by linarith)])
    rw [mul_pow, sq_sqrt D0.le]
    refine (mul_le_mul A (show _ ≤ 1 + 4 / 3 * x * (1 + 1.12 * m) by nlinarith) D0.le (by nlinarith)).trans ?_
    nlinarith [mul_nonneg x0 (sub_nonneg.2 h1), sq_nonneg (m - x), mul_nonneg (sq_nonneg x) (show 0 ≤ 1 / 10 - x by linarith),
      mul_nonneg (sq_nonneg x) (x0.trans h1), mul_nonneg (mul_nonneg (sq_nonneg x) (x0.trans h1)) (show 0 ≤ 1 / 10 - x by linarith),
      sq_nonneg (m ^ 2), mul_nonneg (x0.trans h1) (sub_nonneg.2 h1)]
  rw [normalTilt, D, ← mul_assoc]
  have e : (1 + 2 * r * cosh (u * w)) / 3 = (1 + 2 * r) / 3 * (1 - 2 * r / (1 + 2 * r) + 2 * r / (1 + 2 * r) * cosh (u * w)) := by
    field_simp; ring
  rw [e]
  refine mul_le_mul ((le_mul_inv_iff₀ (sqrt_pos.2 D0)).2 c) (a.trans (exp_le_exp.2 ?_)) (by
    have := one_le_cosh (u * w); have : 0 ≤ 2 * r / (1 + 2 * r) := by positivity
    nlinarith) (by positivity)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b (sq_nonneg _)) zero_le_two).trans_eq ?_
  field_simp

/-- The variance that the tilt bound reads, at tilts up to `m`. -/
def nineVar {R : Type} [DivisionRing R] (m : R) : R := 2 / (3 * (1 - m)) + 9 * (2 / (3 * (1 - 9 * m)))

theorem tiltAt_nine {w μ m : ℝ} (h0 : 0 ≤ μ) (h1 : μ * w ^ 2 ≤ m) (h2 : m ≤ 1 / 90) :
    TiltAt (interval (-4) 8) (fun z => w * z) (w ^ 2 * nineVar m) μ (.ofReal (exp (41 * m ^ 2))) := fun u => by
  have m0 : 0 ≤ m := le_trans (by positivity) h1
  have p1 : 0 < 1 - m := by linarith
  have p2 : 0 < 1 - 9 * m := by linarith
  have one {f : ℤ → ℝ} {v μ C} (h : TiltAt (interval (-1) 2) f v μ C) :
      Tilt (interval (-1) 2) (fun z (_ : Unit) => f z) (fun _ => v) (fun _ => μ) C := fun u => by simpa using h (u ())
  have := Tilt.add (fun _ => by positivity) (fun _ => by positivity) (fun _ => h0) (one (tiltAt_trit h0 h1 (by linarith)))
    (one (tiltAt_trit (w := 3 * w) (m := 9 * m) (by positivity) (le_trans (mul_le_mul_of_nonneg_right
      (div_le_self h0 (le_add_of_nonneg_right (by positivity))) (sq_nonneg _)) (by linarith)) (by linarith))) fun _ => u
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add] at this
  simp only [univ_unique, sum_singleton, prod_singleton, Pi.add_apply, mean_bind, mean_map, mean_interval] at this
  rw [mean_interval]
  convert this using 1
  · simp only [← mul_sum, ← mul_assoc]
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [add_assoc]
    ring_nf
  · rw [nineVar]; congr 3 <;> ring

theorem low_mgf {s : ℝ} (hs : 3 ≤ s) (t : ℝ) : ENNReal.ofReal (exp (t ^ 2 * s ^ 2 / 2)) ≤
    .ofReal ((1 + Gauss.delta 3) / (1 - Gauss.delta 3)) * mean (gauss s) fun z => .ofReal (exp (t * z)) := by
  have d0 := Gauss.delta_nonneg 3
  have d1 := Gauss.delta_lt_one (a := 3) (by norm_num)
  have h := Gauss.mgf_eq (s := s) (by linarith) 0 t
  simp only [sub_zero, zero_add] at h
  rw [h, ← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith)), mul_div_assoc (exp _), mul_left_comm]
  refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (exp_pos _).le ?_)
  rw [← inv_le_iff_one_le_mul₀' (div_pos (by linarith) (by linarith)), inv_div]
  exact (Gauss.theta_ratio_mem (by norm_num) hs _).1

/-- Under a convex quadratic exponent, the uniform value is no wider than a Gaussian of variance `20/3`. -/
theorem nine_le {α : ℝ} (hα : 0 ≤ α) (β γ : ℝ) : mean (interval (-4) 8) (fun z => .ofReal (exp (α * z ^ 2 + β * z + γ))) ≤
    .ofReal ((1 + Gauss.delta 3) / (1 - Gauss.delta 3)) ^ 2 *
      mean (gauss √20) fun z => .ofReal (exp (α * (z / √3) ^ 2 + β * (z / √3) + γ)) := by
  set κ := ENNReal.ofReal ((1 + Gauss.delta 3) / (1 - Gauss.delta 3))
  have s : √(2 * α) ^ 2 = 2 * α := sq_sqrt (by positivity)
  have s3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have s20 : √20 ^ 2 = 20 := sq_sqrt (by norm_num)
  have split (a b : ℝ) : ENNReal.ofReal (exp (a + b)) = .ofReal (exp a) * .ofReal (exp b) := by
    rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  calc _ ≤ mean (interval (-4) 8) fun z => κ * mean (gauss 3) fun k => .ofReal (exp γ) * .ofReal (exp ((√(2 * α) / 3 * k + β) * z)) :=
        mean_mono _ fun z _ => by
          simp only [← split, show ∀ k : ℤ, γ + (√(2 * α) / 3 * k + β) * z = (β * z + γ) + √(2 * α) / 3 * z * k from fun k => by ring]
          simp only [split (β * z + γ), mean_mul]
          rw [add_assoc, split, mul_comm, mul_left_comm]
          refine mul_le_mul_right (le_of_eq_of_le ?_ (low_mgf le_rfl _)) _
          congr 2; rw [mul_pow, div_pow, s]; ring
    _ ≤ κ * mean (gauss 3) fun k => .ofReal (exp γ) * (κ * mean (gauss √20) fun z => .ofReal (exp ((√(2 * α) / 3 * k + β) / √3 * z))) := by
        rw [mean_mul, mean_comm]
        refine mul_le_mul_right (mean_mono _ fun k _ => ?_) _
        rw [mean_mul]
        refine mul_le_mul_right (le_trans ?_ (low_mgf (le_sqrt_of_sq_le (by norm_num)) _)) _
        have := tiltAt_nine (w := 1) (μ := 0) (m := 0) le_rfl (by simp) (by norm_num) (√(2 * α) / 3 * k + β)
        simp only [neg_zero, zero_mul, zero_add, one_mul, normalTilt, nineVar] at this
        refine this.trans_eq ?_
        rw [div_pow _ √3, s3, s20]; norm_num; congr 2; ring
    _ ≤ _ := by
        simp only [← mul_left_comm κ, mean_mul]
        rw [sq, mul_assoc, mean_comm, ← mean_mul]
        refine mul_le_mul_right (mul_le_mul_right (mean_mono _ fun z _ => ?_) _) _
        simp only [show ∀ k : ℤ, (√(2 * α) / 3 * k + β) / √3 * z = β * (z / √3) + √(2 * α) / 3 * (z / √3) * k from fun k => by ring,
          split, mean_mul]
        refine (mul_le_mul_right (mul_le_mul_right (Gauss.mgf_le (s := 3) (by norm_num) _) _) _).trans_eq ?_
        rw [show (√(2 * α) / 3 * (z / √3)) ^ 2 * 3 ^ 2 / 2 = α * (z / √3) ^ 2 by rw [mul_pow, div_pow √_, s]; ring]
        ring

variable {ι β : Type} [Fintype ι] [DecidableEq ι]
theorem mean_pi_update (R : ι → PMF β) (j : ι) (p : PMF β) (g : (ι → β) → ℝ≥0∞) :
    mean (Subgaussian.pi (update R j p)) g = mean (Subgaussian.pi R) fun y => mean p fun b => g (update y j b) := by
  have key (P : ι → PMF β) (g : (ι → β) → ℝ≥0∞) : mean (Subgaussian.pi P) g = ∑' z : {k // k ≠ j} → β,
      (∏ k : {k // k ≠ j}, P k (z k)) * mean (P j) fun b => g ((Equiv.funSplitAt j β).symm (b, z)) := by
    unfold mean
    rw [← (Equiv.funSplitAt j β).symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine tsum_congr fun z => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    have h2 : ∏ k : {k // k ≠ j}, P k ((Equiv.funSplitAt j β).symm (b, z) k) = ∏ k : {k // k ≠ j}, P k (z k) :=
      prod_congr rfl fun k _ => by simp [k.2]
    rw [pi_apply, Fintype.prod_eq_mul_prod_subtype_ne _ j, h2]
    simp [mul_assoc, mul_left_comm]
  have e (z) (b b' : β) : update ((Equiv.funSplitAt j β).symm (b, z)) j b' = (Equiv.funSplitAt j β).symm (b', z) := by
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  rw [key, key]
  simp only [e, mean_const, update_self]
  exact tsum_congr fun z => congrArg (· * _) (prod_congr rfl fun k _ => by rw [update_of_ne k.2])

/-- If each coordinate may be swapped at a factor `C`, all may be swapped. -/
theorem swap_all {P Q : ι → PMF β} {g : (ι → β) → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ j y, mean (P j) (fun b => g (update y j b)) ≤ C * mean (Q j) fun b => g (update y j b)) :
    mean (Subgaussian.pi P) g ≤ C ^ Fintype.card ι * mean (Subgaussian.pi Q) g := by
  suffices ∀ s : Finset ι, mean (Subgaussian.pi (s.piecewise P Q)) g ≤ C ^ #s * mean (Subgaussian.pi Q) g by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [piecewise_insert, mean_pi_update, card_insert_of_notMem hj, pow_succ', mul_assoc]
    refine (mean_mono _ fun y _ => h j y).trans ?_
    rw [mean_mul, ← mean_pi_update, ← piecewise_eq_of_notMem s P Q hj, update_eq_self]
    exact mul_le_mul_right ih _

/-- The energy is a quadratic in each coefficient, with the same leading term at all roots. -/
theorem energy_update {κ : Type} [Fintype κ] [DecidableEq κ] (σ : κ → ℝ) (y : κ × Fin 256 → ℝ) (c : κ × Fin 256) :
    ∃ b g : Fin 128 → ℝ, ∀ t j, energy σ (update y c t) j = t ^ 2 / σ c.1 ^ 2 + t * b j + g j := by
  obtain ⟨p, k⟩ := c
  let a := fun j : Fin 128 => Spectral.ev (fun i => update y (p, k) 0 (p, i)) (Spectral.zz j)
  refine ⟨fun j => 2 * (a j * starRingEnd ℂ (Spectral.zz j ^ (k : ℕ))).re / σ p ^ 2, energy σ (update y (p, k) 0), fun t j => ?_⟩
  have e : Spectral.ev (fun i => update y (p, k) t (p, i)) (Spectral.zz j) = a j + t * Spectral.zz j ^ (k : ℕ) := by
    simp only [a, Spectral.ev]
    rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ _ (mem_univ k), update_self, update_self, sum_congr rfl fun i hi => by
      rw [update_of_ne (by simpa using ne_of_mem_erase hi), ← update_of_ne (a' := (p, k)) (by simpa using ne_of_mem_erase hi) 0 y]]
    simp [add_comm]
  unfold energy
  rw [← add_sum_erase _ _ (mem_univ p), ← add_sum_erase _ _ (mem_univ p), e, sum_congr rfl fun q hq => by
    rw [show (fun i => update y (p, k) t (q, i)) = fun i => update y (p, k) 0 (q, i) from funext fun i => by
      rw [update_of_ne (by simp [ne_of_mem_erase hq]), update_of_ne (by simp [ne_of_mem_erase hq])]]]
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_eq_norm_sq (_ ^ _), norm_pow, Spectral.zz_norm,
    Complex.normSq_ofReal, map_mul, Complex.conj_ofReal, mul_left_comm (a j), Complex.re_ofReal_mul, ← Complex.sq_norm]
  ring
end Common.Spectrum
