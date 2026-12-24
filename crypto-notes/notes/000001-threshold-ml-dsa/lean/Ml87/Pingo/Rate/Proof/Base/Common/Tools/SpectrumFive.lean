import Ml87.Glaze.Common.Tools.SpectrumEnergy
import Ml87.Glaze.Game.Proof.Heavy.Scores
import Ml87.Pingo.Rate.Proof.Base.Common.Tools.GaussMass
import Ml87.Glaze.Common.Tools.SpectrumTilt
-- After `Common.Tools.SpectrumNine`, for five values.
/-! # The uniform distribution on five values, against a Gaussian of its variance -/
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

/-- The variance that the tilt bound reads, at tilts up to `m`. -/
def fiveVar {R : Type} [DivisionRing R] (m : R) : R := 2 / (1 - 27 / 10 * m)

theorem five_var {x m r s v : ℝ} (x0 : 0 ≤ x) (xm : x ≤ m) (h2 : m ≤ 1 / 30) (r0 : 0 < r) (s0 : 0 < s) (r2 : 1 - x ≤ r) (s1 : s * (1 + 4 * x) ≤ 1)
    (v0 : 0 < v) (v2 : v * (1 - 27 / 10 * m) = 2) : 4 * ((r / 2 + 2 * s) / (1 + 2 * r + 2 * s)) ≤ v / (1 + 2 * x * v) := by
  have k1 : s * (2 + 5.2 * x) ≤ 1 + (1 - x) * (1 - 1.3 * x) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 1 + 4 * x by positivity)
    nlinarith [mul_le_mul_of_nonneg_right s1 (show 0 ≤ 2 + 5.2 * x by positivity), mul_nonneg x0 (show 0 ≤ 1 / 30 - x by linarith), pow_nonneg x0 3]
  have k : (2 * r + 8 * s) * (1 / 2 + 0.65 * x) ≤ 1 + 2 * r + 2 * s := by
    nlinarith [mul_le_mul_of_nonneg_right r2 (show 0 ≤ 1 - 1.3 * x by linarith)]
  have k2 : 1 + 2 * x * v ≤ v * (1 / 2 + 0.65 * x) := by nlinarith [mul_le_mul_of_nonneg_left xm v0.le]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = (2 * r + 8 * s) * (1 + 2 * x * v) := by ring
    _ ≤ (2 * r + 8 * s) * (v * (1 / 2 + 0.65 * x)) := mul_le_mul_of_nonneg_left k2 (by positivity)
    _ = v * ((2 * r + 8 * s) * (1 / 2 + 0.65 * x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left k v0.le
theorem five_mass {x m r s v y : ℝ} (x0 : 0 ≤ x) (xm : x ≤ m) (h2 : m ≤ 1 / 30) (r0 : 0 < r) (s0 : 0 < s) (r3 : r ≤ 1 - x + x ^ 2 / 2)
    (s3 : s ≤ 1 - 4 * x + (4 * x) ^ 2 / 2) (v0 : 0 < v) (v2 : v * (1 - 27 / 10 * m) = 2) (y1 : x * m ≤ y) :
    (1 + 2 * r + 2 * s) / 5 * √(1 + 2 * x * v) ≤ exp (6 * y) := by
  have m0 : 0 ≤ m := x0.trans xm
  have y0 : 0 ≤ y := (mul_nonneg x0 m0).trans y1
  refine le_trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2 (add_one_le_exp _)
  have v1 : v ≤ 2 * (1 + 3 * m) := le_of_mul_le_mul_right (by rw [v2]; nlinarith) (show 0 < 1 - 27 / 10 * m by linarith)
  have A : ((1 + 2 * r + 2 * s) / 5) ^ 2 ≤ 1 - 4 * x + 10.8 * x ^ 2 :=
    (pow_le_pow_left₀ (by positivity) (show _ ≤ 1 - 2 * x + 3.4 * x ^ 2 by linarith) 2).trans (by
      nlinarith [mul_nonneg (pow_nonneg x0 3) (show 0 ≤ 1 - x by linarith)])
  have y2 : (1 - 4 * x + 10.8 * x ^ 2) * (1 + 4 * x + 12 * (x * m)) ≤ 1 + 12 * (x * m) := by
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 / 30 - x by linarith), mul_nonneg (mul_nonneg (sq_nonneg x) m0) (show 0 ≤ 1 / 30 - x by linarith),
      mul_nonneg (sq_nonneg x) m0, sq_nonneg x]
  rw [mul_pow, sq_sqrt (by positivity)]
  refine (mul_le_mul A (show _ ≤ 1 + 4 * x + 12 * (x * m) by nlinarith) (by positivity) (by nlinarith)).trans (y2.trans ?_)
  nlinarith [sq_nonneg y]

theorem tiltAt_five {w μ m₁ m : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ m₁) (h1' : m₁ ≤ m) (hw : w ^ 2 ≤ 1) (h2 : m ≤ 1 / 30) :
    TiltAt (interval (-2) 4) (fun z => w * z) (w ^ 2 * fiveVar m) μ (.ofReal (exp (6 * (m₁ * m) * w ^ 2))) := fun u => by
  set x := μ * w ^ 2 with hx
  have x0 : 0 ≤ x := by positivity
  have n0 : 0 ≤ m₁ := h0.trans h1
  have m0 : 0 ≤ m := n0.trans h1'
  have xy : x ≤ m₁ * w ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg w)
  have xm : x ≤ m := (xy.trans (mul_le_of_le_one_right n0 hw)).trans h1'
  have two (y : ℝ) (y0 : 0 ≤ y) : 0 < exp (-y) ∧ exp (-y) * (1 + y) ≤ 1 ∧ 1 - y ≤ exp (-y) ∧ exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    refine ⟨exp_pos _, by rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]; linarith [add_one_le_exp y], by linarith [add_one_le_exp (-y)], ?_⟩
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [quadratic_le_exp_of_nonneg y0, mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg y0)
      (show 0 ≤ 1 - y + y ^ 2 / 2 by nlinarith), sq_nonneg (y ^ 2)]
  obtain ⟨r0, r1, r2, r3⟩ := two x x0
  obtain ⟨s0, s1, s2, s3⟩ := two (4 * x) (by positivity)
  have left : mean (interval (-2) 4) (fun z => .ofReal (exp (-μ * (w * z) ^ 2 + u * (w * z)))) =
      .ofReal ((1 + 2 * exp (-x) * cosh (u * w) + 2 * exp (-(4 * x)) * cosh (2 * (u * w))) / 5) := by
    rw [mean_interval, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num), cosh_eq, cosh_eq]
    refine congrArg _ ?_
    have e (k : ℝ) : exp (-μ * (w * k) ^ 2 + u * (w * k)) = exp (-(k ^ 2 * x)) * exp (k * (u * w)) := by
      rw [← exp_add, hx]; congr 1; ring
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, e]
    norm_num
    ring
  rw [left, ← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  generalize exp (-x) = r at *
  generalize exp (-(4 * x)) = s at *
  set v := fiveVar m with hv
  have m1 : 0 < 1 - 27 / 10 * m := by linarith
  have v0 : 0 < v := div_pos two_pos m1
  have v2 : v * (1 - 27 / 10 * m) = 2 := div_mul_cancel₀ _ m1.ne'
  have D : 1 + 2 * μ * (w ^ 2 * v) = 1 + 2 * x * v := by rw [hx]; ring
  have D0 : 0 < 1 + 2 * x * v := by positivity
  have Z0 : 0 < 1 + 2 * r + 2 * s := by positivity
  set p := (r / 2 + 2 * s) / (1 + 2 * r + 2 * s) with hp
  have a := three_point (p := p) (by rw [hp, le_div_iff₀ Z0]; nlinarith) (2 * (u * w))
  have b : 4 * p ≤ v / (1 + 2 * x * v) := five_var x0 xm h2 r0 s0 r2 s1 v0 v2
  have c := five_mass x0 xm h2 r0 s0 r3 s3 v0 v2 (y := m₁ * m * w ^ 2) ((mul_le_mul_of_nonneg_right xy m0).trans_eq (by ring))
  rw [show 6 * (m₁ * m * w ^ 2) = 6 * (m₁ * m) * w ^ 2 by ring] at c
  rw [normalTilt, D, ← mul_assoc (exp _)]
  have e : (1 + 2 * r * cosh (u * w) + 2 * s * cosh (2 * (u * w))) / 5 ≤ (1 + 2 * r + 2 * s) / 5 * (1 - p + p * cosh (2 * (u * w))) := by
    have e1 : (1 + 2 * r + 2 * s) / 5 * (1 - p + p * cosh (2 * (u * w))) =
        (1 + 2 * r + 2 * s + (r / 2 + 2 * s) * (cosh (2 * (u * w)) - 1)) / 5 := by rw [hp]; field_simp; ring
    rw [e1, cosh_two_mul, sinh_sq]
    nlinarith [mul_nonneg r0.le (sq_nonneg (cosh (u * w) - 1))]
  have pos : 0 ≤ 1 - p + p * cosh (2 * (u * w)) := by
    have := one_le_cosh (2 * (u * w)); have : 0 ≤ p := by positivity
    nlinarith
  refine e.trans (mul_le_mul ((le_mul_inv_iff₀ (sqrt_pos.2 D0)).2 c) (a.trans (exp_le_exp.2 ?_)) pos (by positivity))
  refine (show p * (2 * (u * w)) ^ 2 / 2 = 4 * p * (u * w) ^ 2 / 2 by ring).trans_le
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b (sq_nonneg _)) zero_le_two).trans_eq ?_)
  field_simp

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

/-- Under a convex quadratic exponent, the uniform value is no wider than a Gaussian of variance 2. -/
theorem five_le {α : ℝ} (hα : 0 ≤ α) (β γ : ℝ) : mean (interval (-2) 4) (fun z => .ofReal (exp (α * z ^ 2 + β * z + γ))) ≤
    .ofReal ((1 + Gauss.delta 3) / (1 - Gauss.delta 3)) ^ 2 *
      mean (gauss √18) fun z => .ofReal (exp (α * (z / √9) ^ 2 + β * (z / √9) + γ)) := by
  set κ := ENNReal.ofReal ((1 + Gauss.delta 3) / (1 - Gauss.delta 3))
  have s : √(2 * α) ^ 2 = 2 * α := sq_sqrt (by positivity)
  have s3 : √9 ^ 2 = 9 := sq_sqrt (by norm_num)
  have s18 : √18 ^ 2 = 18 := sq_sqrt (by norm_num)
  have split (a b : ℝ) : ENNReal.ofReal (exp (a + b)) = .ofReal (exp a) * .ofReal (exp b) := by
    rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  calc _ ≤ mean (interval (-2) 4) fun z => κ * mean (gauss 3) fun k => .ofReal (exp γ) * .ofReal (exp ((√(2 * α) / 3 * k + β) * z)) :=
        mean_mono _ fun z _ => by
          simp only [← split, show ∀ k : ℤ, γ + (√(2 * α) / 3 * k + β) * z = (β * z + γ) + √(2 * α) / 3 * z * k from fun k => by ring]
          simp only [split (β * z + γ), mean_mul]
          rw [add_assoc, split, mul_comm, mul_left_comm]
          refine mul_le_mul_right (le_of_eq_of_le ?_ (low_mgf le_rfl _)) _
          congr 2; rw [mul_pow, div_pow, s]; ring
    _ ≤ κ * mean (gauss 3) fun k => .ofReal (exp γ) * (κ * mean (gauss √18) fun z => .ofReal (exp ((√(2 * α) / 3 * k + β) / √9 * z))) := by
        rw [mean_mul, mean_comm]
        refine mul_le_mul_right (mean_mono _ fun k _ => ?_) _
        rw [mean_mul]
        refine mul_le_mul_right (le_trans ?_ (low_mgf (le_sqrt_of_sq_le (by norm_num)) _)) _
        have := tiltAt_five (w := 1) (μ := 0) (m₁ := 0) (m := 0) le_rfl le_rfl le_rfl (by simp) (by norm_num) (√(2 * α) / 3 * k + β)
        simp only [neg_zero, zero_mul, zero_add, one_mul, normalTilt, fiveVar] at this
        refine this.trans_eq ?_
        rw [div_pow _ √9, s3, s18]; norm_num; congr 2; ring
    _ ≤ _ := by
        simp only [← mul_left_comm κ, mean_mul]
        rw [sq, mul_assoc, mean_comm, ← mean_mul]
        refine mul_le_mul_right (mul_le_mul_right (mean_mono _ fun z _ => ?_) _) _
        simp only [show ∀ k : ℤ, (√(2 * α) / 3 * k + β) / √9 * z = β * (z / √9) + √(2 * α) / 3 * (z / √9) * k from fun k => by ring,
          split, mean_mul]
        refine (mul_le_mul_right (mul_le_mul_right (Gauss.mgf_le (s := 3) (by norm_num) _) _) _).trans_eq ?_
        rw [show (√(2 * α) / 3 * (z / √9)) ^ 2 * 3 ^ 2 / 2 = α * (z / √9) ^ 2 by rw [mul_pow, div_pow √_, s]; ring]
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
