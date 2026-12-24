import EarnedNearer.Proof.Lattice
import EarnedNearer.Proof.Mixture
import EarnedNearer.Proof.Costs
/-! # One holder: the exponent, the clipped mass and the rate -/
noncomputable section
namespace EarnedNearer
open Classical Finset MeasureTheory ProbabilityTheory Real Common RimeCapped
open Smoothing (epsM dualVar red)
open Subgaussian (pi)
open scoped ENNReal Matrix
variable {k ι : Type} [Fintype k] [DecidableEq k] [Fintype ι] {A : Matrix k ι Fq} {V U : ι → ℝ} {κ : Choice} {h0 M : ℝ} {g t : ℕ}

theorem phi_shift (V a b : ι → ℝ) : phi V (fun j => a j + b j) = phi V a * exp (-ip V a b - ip V b b / 2) := by
  simp only [phi, ip, dens_add, prod_mul_distrib, ← exp_sum, sum_sub_distrib, sum_neg_distrib, sum_div]
theorem ip_self_nonneg (hV : ∀ j, 0 < V j) (v : ι → ℝ) : 0 ≤ ip V v v := sum_nonneg fun j _ => div_nonneg (mul_self_nonneg _) (hV j).le
theorem len_sq (hV : ∀ j, 0 < V j) (v : ι → ℝ) : len V v ^ 2 = ip V v v := by
  rw [len, sq_sqrt (sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hV j).le)]; simp only [ip, sq]
theorem ip_add (V a b d : ι → ℝ) : ip V (fun j => a j + b j) d = ip V a d + ip V b d := by
  simp only [ip, add_mul, add_div, sum_add_distrib]
theorem ip_scale (V x d : ι → ℝ) (c r : ℝ) : ip (c • V) x (r • d) = r / c * ip V x d := by
  simp only [ip, mul_sum, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun j _ => by ring
theorem ip_unit (hV : ∀ j, 0 < V j) {v : ι → ℝ} (h : 0 < len V v) {c : ℝ} (hc : 0 < c) :
    ip (c • V) ((√c / len V v) • v) ((√c / len V v) • v) = 1 := by
  have e : ip V ((√c / len V v) • v) v = √c / len V v * ip V v v := by
    simp only [ip, mul_sum, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [ip_scale, e, ← len_sq hV]
  field_simp
  rw [sq_sqrt hc.le]
theorem eq_zero_of_len (hV : ∀ j, 0 < V j) {v : ι → ℝ} (h : len V v = 0) : v = 0 := by
  have e := len_sq hV v
  rw [h, sq, mul_zero, eq_comm, ip, sum_eq_zero_iff_of_nonneg fun j _ => div_nonneg (mul_self_nonneg _) (hV j).le] at e
  exact funext fun j => mul_self_eq_zero.1 ((div_eq_zero_iff.1 (e j (mem_univ _))).resolve_right (hV j).ne')
theorem exp_neg_theta (hV : ∀ j, 0 < V j) (hM : 0 < M) (v : ι → ℝ) (y : ι → ℤ) :
    exp (-theta V M v y) = M * exp (ip V (fun j => y j) v + ip V v v / 2) := by
  have p := phi_pos hV fun j => (y j : ℝ)
  rw [theta, phi_shift V (fun j => y j) v, exp_neg, exp_log (by positivity), mul_comm M (phi _ _), mul_div_mul_left _ _ p.ne', inv_div,
    div_eq_mul_inv, ← exp_neg]
  congr 2; ring
theorem theta_eq (hV : ∀ j, 0 < V j) (hM : 0 < M) (v : ι → ℝ) (y : ι → ℤ) :
    theta V M v y = len V v ^ 2 / 2 - log M - ip V (fun j => y j + v j) v := by
  have e := congrArg log (exp_neg_theta hV hM v y)
  rw [log_exp, log_mul hM.ne' (exp_pos _).ne', log_exp] at e
  rw [ip_add V (fun j => y j) v, len_sq hV]; linarith
omit [DecidableEq k] in
theorem weight_mul_exp (hV : ∀ j, 0 < V j) (hM : 0 < M) (v : ι → ℝ) (w : k → Fq) (y : ι → ℤ) :
    weight A V v w y * exp (-theta V M v y) = M * weight A V 0 w y := by
  unfold weight
  split_ifs
  · rw [exp_neg_theta hV hM, phi_shift V (fun j => y j) v, mul_left_comm, mul_assoc, ← exp_add]
    simp
  · rw [zero_mul, mul_zero]
omit [DecidableEq k] in
theorem weight_mul_exp_sq (hV : ∀ j, 0 < V j) (hM : 0 < M) (v : ι → ℝ) (w : k → Fq) (y : ι → ℤ) :
    weight A V v w y * exp (-theta V M v y) ^ 2 = M ^ 2 * exp (len V v ^ 2) * weight A V (-v) w y := by
  unfold weight
  split_ifs
  · have e1 : ip V (fun j => (y j : ℝ)) (-v) = -ip V (fun j => y j) v := by simp [ip, neg_div]
    have e2 : ip V (-v) (-v) = ip V v v := by simp [ip]
    rw [exp_neg_theta hV hM, phi_shift V (fun j => y j) v, phi_shift V (fun j => y j) (-v), e1, e2, len_sq hV, mul_pow, ← exp_nat_mul]
    generalize ip V (fun j => (y j : ℝ)) v = a, ip V v v = b, phi V (fun j => (y j : ℝ)) = D
    have : exp (-a - b / 2) * exp ((2 : ℕ) * (a + b / 2)) = exp b * exp (- -a - b / 2) := by
      rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
    linear_combination D * M ^ 2 * this
  · rw [zero_mul, mul_zero]
theorem convex_ramp {H : ℝ → ℝ} (h : Ramp H) (c b : ℝ) : ConvexOn ℝ Set.univ fun x => H (c + b * x) :=
  ⟨convex_univ, fun x _ y _ r s r0 s0 rs => by
    refine le_of_eq_of_le (congrArg H ?_) (h.convex.2 (Set.mem_univ (c + b * x)) (Set.mem_univ (c + b * y)) r0 s0 rs)
    simp only [smul_eq_mul]
    linear_combination (-c) * rs⟩

/-- A ramp of θ under a Gaussian of covariance τ Σ on the coset, centred at X - v. -/
theorem ramp_theta {H : ℝ → ℝ} (h : Ramp H) (hV : ∀ j, 0 < V j) (hM : 1 < M) {τ : ℝ} (hτ : 0 < τ) {κ : Choice} (h0 : 0 < κ.ζ) (h1 : κ.ζ < 1) (z0 : 0 < κ.ζ')
    (z1 : κ.ζ' < 1) (g0 : 0 < κ.g0) (hε : epsM A (fun j => dualVar (κ.ζ * (τ • V) j)) ≤ κ.ε) (v X : ι → ℝ) (w : k → Fq) :
    ∑' y : ι → ℤ, ENNReal.ofReal (weight A (τ • V) (fun j => v j - X j) w y) * .ofReal (H (theta V M v y)) ≤
      .ofReal ((1 + κ.narrow) / vol k) *
        ∫⁻ x, .ofReal (H (len V v ^ 2 / 2 - log M - ip V X v + len V v * √τ / √(1 - κ.ζ') * x)) ∂gaussianReal 0 1 := by
  have M0 := zero_lt_one.trans hM
  have ν0 : 0 ≤ len V v := sqrt_nonneg _
  rcases ν0.eq_or_lt with c | c
  · obtain rfl := eq_zero_of_len hV c.symm
    have l := log_nonneg hM.le
    have e (y : ι → ℤ) : H (theta V M 0 y) = 0 := h.zero _ (by rw [theta_eq hV M0, ← c]; simpa [ip] using l)
    simp only [e, ENNReal.ofReal_zero, mul_zero, tsum_zero, zero_le]
  have key := ramp_sum A (U := τ • V) (fun j => mul_pos hτ (hV j)) (ip_unit hV c hτ) h0 h1 z0 z1 g0 hε
    (convex_ramp h (len V v ^ 2 / 2 - log M - ip V X v) (len V v * √τ)) (fun _ => h.nonneg _) (fun j => v j - X j) w
  refine le_of_eq_of_le (tsum_congr fun y => ?_) (key.trans_eq ?_)
  · rw [← ENNReal.ofReal_mul (weight_nonneg _ _ _ _ _), theta_eq hV M0, ip_scale]
    have e : ip V (fun j => y j + v j) v = ip V (fun j => y j + (v j - X j)) v + ip V X v := by
      rw [← ip_add]; simp only [add_assoc, sub_add_cancel]
    have r : len V v * √τ * (√τ / len V v / τ) = 1 := by
      field_simp; rw [sq_sqrt hτ.le]
    rw [e]
    congr 3
    linear_combination ip V (fun j => y j + (v j - X j)) v * r
  · simp only [Choice.narrow, div_mul_eq_mul_div (len V v * √τ), mul_div_assoc (len V v * √τ)]

theorem Good.above (G : Good κ A V) (hV : ∀ j, 0 < V j) (h : 0 < κ.ζ) (hU : ∀ j, κ.ζ * V j ≤ U j) :
    epsM A (fun j => dualVar (U j)) ≤ κ.ε :=
  (Smoothing.epsM_mono _ (fun j => Smoothing.dualVar_pos ((mul_pos h (hV j)).trans_le (hU j)))
    fun j => Smoothing.dualVar_anti (mul_pos h (hV j)) (hU j)).trans G
theorem Fit.half (F : Fit κ h0 M g t) (hV : ∀ j, 0 < V j) (G : Good κ A V) : Half A V κ.ε :=
  ⟨hV, G.above hV F.smoothing.1.1 fun j => by nlinarith [hV j, F.smoothing.1.2], F.smoothing.2.1.2.trans_lt (by norm_num)⟩
theorem Half.mean_le {ε : ℝ} (h : Half A V ε) (v : ι → ℝ) (w : k → Fq) (G : (ι → ℤ) → ℝ≥0∞) :
    mean (weighted (weight A V v w)) G ≤ .ofReal (vol k / (1 - ε)) * ∑' y, .ofReal (weight A V v w y) * G y := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => (mul_le_mul' (h.ideal_le v w y) le_rfl).trans_eq ?_
  rw [ENNReal.ofReal_mul (div_pos vol_pos (sub_pos.2 h.lt)).le, mul_assoc]
/-- The mean of a value whose product with the weight is a multiple of another weight. -/
theorem Half.mean_moved {ε c : ℝ} (h : Half A V ε) (hc : 0 ≤ c) (v u : ι → ℝ) (w : k → Fq) {G : (ι → ℤ) → ℝ}
    (e : ∀ y, weight A V v w y * G y = c * weight A V u w y) :
    mean (weighted (weight A V v w)) (fun y => .ofReal (G y)) ≤ .ofReal ((1 + ε) / (1 - ε) * c) := by
  have e1 := sub_pos.2 h.lt; have Q := vol_pos (k := k)
  refine (h.mean_le v w _).trans ?_
  simp only [← ENNReal.ofReal_mul (weight_nonneg _ _ _ _ _), e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg hc (weight_nonneg _ _ _ _ _)) ((summable_weight h.pos u w).mul_left c),
    tsum_mul_left, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.mass_le h.self u w) hc)
    (by positivity)).trans_eq ?_)
  field_simp
theorem band_bounds {d0 θ r : ℝ} (h : InBand d0 θ r) :
    0 ≤ r * exp (-θ) ∧ r * exp (-θ) ≤ 1 ∧ 1 - r * exp (-θ) ≤ max θ 0 + d0 * exp (-θ) := by
  obtain ⟨r0, lo, hi⟩ := h
  have T0 := exp_pos (-θ)
  have e : exp θ * exp (-θ) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  refine ⟨by positivity, (mul_le_mul_of_nonneg_right (hi.trans (min_le_right _ _)) T0.le).trans_eq e, ?_⟩
  have l := mul_le_mul_of_nonneg_right lo T0.le
  rcases le_total 0 θ with c | c
  · rw [min_eq_left (one_le_exp c)] at l
    rw [max_eq_left c]; linarith [add_one_le_exp (-θ)]
  · rw [min_eq_right (exp_le_one_iff.2 c)] at l
    rw [max_eq_right c]; linarith

variable (F : Fit κ h0 M g t) (hV : ∀ j, 0 < V j) (G : Good κ A V) (v : ι → ℝ) (w : k → Fq)
include F hV G
theorem tsum_ramp_le {H : ℝ → ℝ} (h : Ramp H) : ∑' y, ENNReal.ofReal (weight A V v w y) * .ofReal (H (theta V M v y)) ≤
    .ofReal ((1 + κ.narrow) / vol k) * .ofReal (κ.meanOf M H (len V v)) := by
  obtain ⟨⟨a0, a1⟩, ⟨e0, -⟩, ⟨z0, z1⟩, g0, -⟩ := F.smoothing
  have key := ramp_theta (A := A) h hV F.orders.1 one_pos a0 (by linarith) z0 z1 g0 (by rw [one_smul]; exact G) v 0 w
  simp only [one_smul, Pi.zero_apply, sub_zero] at key
  refine key.trans_eq ?_
  rw [h.ofReal_meanOf]
  congr 1
  refine lintegral_congr fun x => ?_
  simp only [Choice.wide, ip, Pi.zero_apply, zero_mul, zero_div, sum_const_zero, sqrt_one]
  congr 2; ring
theorem mean_ramp_le : mean (weighted (weight A V v w)) (fun y => .ofReal (max (theta V M v y) 0)) ≤
    .ofReal (κ.en * κ.meanOf M (max · 0) (len V v)) := by
  have h := F.half hV G
  have e1 := sub_pos.2 h.lt; have Q := vol_pos (k := k)
  refine (h.mean_le v w _).trans ((mul_le_mul' le_rfl (tsum_ramp_le F hV G v w ramp_max)).trans_eq ?_)
  have en0 : 0 ≤ κ.en := by linarith [F.e1_ge, F.e1_le_en]
  rw [ENNReal.ofReal_mul en0, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Choice.en]
  congr 2
  field_simp
variable {v} {p : (ι → ℤ) → ℝ} (hc : κ.clip M (len V v) ≤ 1 / 2) (hp : ∀ y, InBand κ.d0 (theta V M v y) (p y))
include hp
omit F G [DecidableEq k] in
theorem summable_kept : Summable fun y => weight A V v w y * (p y * exp (-theta V M v y)) :=
  (summable_weight hV v w).of_nonneg_of_le (fun y => mul_nonneg (weight_nonneg _ _ _ _ _) (band_bounds (hp y)).1)
    fun y => mul_le_of_le_one_right (weight_nonneg _ _ _ _ _) (band_bounds (hp y)).2.1
/-- The rate at which an ideal draw is kept is at least 1 less the clipped mass. -/
theorem le_rate : 1 - κ.clip M (len V v) ≤ (∑' y, weight A V v w y * (p y * exp (-theta V M v y))) / ∑' y, weight A V v w y := by
  have h := F.half hV G
  have M0 := zero_lt_one.trans F.orders.1
  have d0 := F.orders.2.2
  have Z0 := h.mass_pos v w
  have s := summable_weight (A := A) hV v w
  have s' := summable_kept hV w hp (A := A)
  have n (y) : 0 ≤ weight A V v w y / (∑' y, weight A V v w y) := div_nonneg (weight_nonneg _ _ _ _ _) Z0.le
  have e : mean (weighted (weight A V v w)) (fun y => .ofReal (1 - p y * exp (-theta V M v y))) =
      .ofReal (1 - (∑' y, weight A V v w y * (p y * exp (-theta V M v y))) / ∑' y, weight A V v w y) := by
    simp only [mean, h.ideal_apply, ← ENNReal.ofReal_mul (n _), div_mul_eq_mul_div]
    simp only [mul_one_sub]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => div_nonneg (sub_nonneg.2 (mul_le_of_le_one_right (weight_nonneg _ _ _ _ _)
      (band_bounds (hp y)).2.1)) Z0.le) ((s.sub s').div_const _), tsum_div_const, s.tsum_sub s', sub_div, div_self Z0.ne']
  have b : mean (weighted (weight A V v w)) (fun y => .ofReal (1 - p y * exp (-theta V M v y))) ≤ .ofReal (κ.clip M (len V v)) := by
    have en0 : 0 ≤ κ.en := by linarith [F.one_le_e1, F.e1_le_en, h.nonneg]
    refine (mean_mono _ fun y _ => (ENNReal.ofReal_le_ofReal (band_bounds (hp y)).2.2).trans ENNReal.ofReal_add_le).trans ?_
    rw [mean_add, clip_eq, mul_add, ENNReal.ofReal_add (mul_nonneg en0 (ramp_max.meanOf_nonneg _ _ _)) (by positivity)]
    refine add_le_add (mean_ramp_le F hV G v w) ((h.mean_moved (c := M * κ.d0) (by positivity) v 0 w fun y => ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right F.e1_le_en (by positivity))))
    rw [mul_left_comm, weight_mul_exp hV M0]; ring
  rw [e, ENNReal.ofReal_le_ofReal_iff (F.clip_nonneg _)] at b
  linarith
omit G hp [DecidableEq k] in
theorem real_eq (y : ι → ℤ) : (if A *ᵥ red y = w then phi V (fun j => y j) * p y else 0) =
    weight A V v w y * (p y * exp (-theta V M v y)) / M := by
  have M0 := zero_lt_one.trans F.orders.1
  rw [mul_left_comm, weight_mul_exp hV M0, mul_left_comm, mul_div_cancel_left₀ _ M0.ne', weight]
  split_ifs <;> simp [mul_comm]
include hc
theorem kept_pos : 0 < ∑' y, weight A V v w y * (p y * exp (-theta V M v y)) :=
  (div_pos_iff_of_pos_right ((F.half hV G).mass_pos v w)).1 (lt_of_lt_of_le (by linarith) (le_rate F hV G w hp))
/-- The real draw is the ideal draw, kept with the chance p e^-θ. -/
theorem real_apply (y : ι → ℤ) : weighted (fun y : ι → ℤ => if A *ᵥ red y = w then phi V (fun j => y j) * p y else 0) y =
    weighted (weight A V v w) y * .ofReal (p y * exp (-theta V M v y) /
      ((∑' y, weight A V v w y * (p y * exp (-theta V M v y))) / ∑' y, weight A V v w y)) := by
  have h := F.half hV G
  have M0 := zero_lt_one.trans F.orders.1
  have Z0 := h.mass_pos v w
  have U0 := kept_pos F hV G w hc hp
  simp only [real_eq F hV w (v := v)]
  rw [weighted_apply (fun y => div_nonneg (mul_nonneg (weight_nonneg _ _ _ _ _) (band_bounds (hp y)).1) M0.le)
    ((summable_kept hV w hp).div_const _) (by rw [tsum_div_const]; positivity), tsum_div_const, h.ideal_apply,
    ← ENNReal.ofReal_mul (div_nonneg (weight_nonneg _ _ _ _ _) Z0.le)]
  congr 1
  field_simp
end EarnedNearer
