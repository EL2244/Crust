import Ml87.Glaze.Joined.Proof.Honest.Choices
import Ml87.Glaze.Joined.Proof.Ripple.Lines
-- A copy of `Glaze.Joined.Proof.Honest.Provable` at the constants of ML-DSA-87.
/-! # The joined form: an honest proof can hold with a score of moderate size -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Prem
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
variable {R : Rotation} {L : Line} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ} {c : Chal}

/-- For some twist, entry and radius, a score of moderate size meets the relation. -/
def Possible (L : Line) (R : Rotation) (κ : Fin 128 → ℤ) (c : Chal) : Prop :=
  ∃ w ∈ (twisting R).support, ∃ p ∈ (listed κ).support, ∃ r ∈ (radius p w).support, ∃ n : ℤ, |n| ≤ reach L ∧ p.1.Proves L w c r.1 n

/-! ## What the draws can give -/
theorem mem_mix {X β : Type} [MeasurableSpace X] [Inhabited β] [Countable β] (μ : Measure X) [IsProbabilityMeasure μ] {k : X → PMF β}
    (hk : ∀ b, Measurable fun x => k x b) {b : β} (h : ∀ x, b ∈ (k x).support) : b ∈ (mix μ k).support := fun z => by
  rw [mix_apply μ hk, lintegral_eq_zero_iff (hk b)] at z
  exact z.exists.elim h
theorem of_listed {p} (hp : p ∈ (listed κ).support) : p.1.κ = κ ∧ p.1.d = 1 ∧ IsProbabilityMeasure p.2 := by
  obtain ⟨a, ha, m⟩ := (PMF.mem_support_bind_iff ..).1 hp
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  exact ⟨rfl, rfl, look_prob _ (measurable_pure measurable_direction) a ha⟩
theorem radius_prob {p} {w : Twist R} (hp : p ∈ (listed κ).support) {r} (hr : r ∈ (radius p w).support) : IsProbabilityMeasure r.2 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have := (of_listed hp).2.2
  have : IsProbabilityMeasure (within (p.1.shell w)) := within_prob (shell_lt ..)
  have := (Measure.isProbabilityMeasure_map_iff (μ := p.2.prod (within (p.1.shell w))) (f := fun y => (y.2, y.2 • R.exact w.1.word y.1)) (by fun_prop)).2 inferInstance
  have := look_prob _ (measurable_pure (f := fun y : ℝ × Vec 257 => round (2 ^ 10 * y.1)) (measurable_round.comp (measurable_fst.const_mul _))) y hy
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
theorem measurable_widened (n : ℤ) : Measurable fun g => dithered (L.widened x κ c g) n :=
  (measurable_dithered n).comp (by unfold Line.widened Party.padded; fun_prop)
/-- After each entry and radius, each nonce with a kept image and each score can come. -/
theorem mem_drawn (h : Honest (images A) (2⁻¹ ^ 110) (Rip.partyAt L x κ c)) {w : Twist R} {p} (hp : p ∈ (listed κ).support) {r} (hr : r ∈ (radius p w).support)
    {y : Pair} (hy : ∀ i, image A y i ≠ -1) (n : ℤ) :
    ∃ d ∈ (committed L A x p w).support, d.1.1 = r.1 ∧ d.2 = y ∧ n ∈ (scored L x p.1.κ d.1.2 c).support := by
  obtain ⟨y, rfl⟩ : ∃ y', parts y' = y := (partsEquiv ℤ).surjective y
  have := radius_prob hp hr
  have m (y) : Measurable fun g : Vec 257 => nonceLaw (images A) (Rip.partyAt L x κ c) (√(1 + L.t) • g) y :=
    (measurable_nonceLaw h.2.1 h.2.2 (by norm_num) y).comp (measurable_const_smul _)
  have my := mem_mix r.2 m fun g => Path.mem_nonceLaw h _ (y := y) (by rw [mem_good]; exact hy)
  have := posterior_prob r.2 m my
  rw [committed, (of_listed hp).1]
  exact ⟨((r.1, _), parts y), (PMF.mem_support_bind_iff ..).2 ⟨r, hr, (PMF.mem_support_bind_iff ..).2
    ⟨_, (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩, rfl, rfl,
    @mem_mix _ _ _ _ _ _ this _ measurable_widened _ fun _ => Path.mem_dithered _ n⟩

/-! ## The score is seldom large -/
/-- For every twist the latent is spherical with the true radius. -/
theorem mean_latent (w : Twist R) (H : ℤ → ℝ≥0∞) : mean (listed κ) (fun p => mean (radius p w) fun r => mean (scored L x κ r.2 c) H) =
    ∫⁻ g, mean (dithered (L.widened x κ c g)) H ∂spherical shells := by
  have m : Measurable fun g => mean (dithered (L.widened x κ c g)) H := measurable_mean measurable_widened fun _ => measurable_const
  rw [← mean_source ⟨w.1.word, 0, w.2.1, w.2.2⟩ m, ← mean_front (κ := κ) _ (K := fun _ _ ν => mean (scored L x κ ν c) H)
    (G := fun _ _ g => mean (dithered (L.widened x κ c g)) H) (fun _ _ => m) fun _ _ ν _ => mean_mix ν measurable_widened H]
  simp only [listed, Game.listed, radius, mean_bind', mean_pure', mean_map]
  rfl
theorem reach_ge (h : L ∈ lines) : 2.1 * L.B + 185 * L.t ≤ reach L * unit := by
  have b : L.B ≤ L.bt / 10 ^ 5 := by
    rw [Line.B, Line.b, div_le_iff₀ (Rip.lineFacts h).scale]
    exact (Int.floor_le _).trans_eq (by ring)
  have u : 2.1 / 10 ^ 5 ≤ 12500000 * unit := by have := log_two_gt_d9; unfold unit; linarith
  have := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) L.bt)
  rw [reach, Line.t]; push_cast; linarith
theorem shells_le : shells ≤ ENNReal.ofReal 1.01 • chiLaw 257 := Measure.le_iff'.2 fun s => by
  rw [shells_eq, Measure.add_apply, Measure.smul_apply, smul_eq_mul, show (1.01 : ℝ) = 1 + 0.01 by norm_num, ENNReal.ofReal_add zero_le_one (by norm_num),
    ENNReal.ofReal_one, add_mul, one_mul]
  refine add_le_add (inner_le s) ((extra_le s).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
  exact (rpow_le_rpow_of_exponent_le (z := -7) one_le_two (by norm_num)).trans (by norm_num)
/-- A latent that is short, with a small product, gives a score of moderate size. -/
theorem score_le (h : L ∈ lines) {P : Rip.Signs} (hB : P.len = L.B / √(1 + L.t)) {g : Vec 257} (a : |⟪√(1 + L.t) • P.key, g⟫| < 2 * L.B) (b : ‖g‖ ≤ 25) :
    |Rip.wscore L.t P g| ≤ 2.08 * L.B + 185 * L.t := by
  obtain ⟨t0, t1⟩ := (Rip.lineFacts h).t
  obtain ⟨b0, b1⟩ := (Rip.lineFacts h).B
  have l0 : L.t - L.t ^ 2 ≤ log (1 + L.t) := le_trans (by
    have : (1 + L.t)⁻¹ ≤ 1 - L.t + L.t ^ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith [pow_pos (show 0 < L.t by linarith) 3]
    linarith) (one_sub_inv_le_log_of_pos (by linarith))
  have l1 : log (1 + L.t) ≤ L.t := (log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
  have q0 : 0 ≤ P.len ^ 2 := sq_nonneg _
  have q1 : P.len ^ 2 ≤ L.B ^ 2 := by
    rw [hB, div_pow, sq_sqrt (by linarith)]
    exact div_le_self (sq_nonneg _) (by linarith)
  have g0 : 0 ≤ L.t * ‖g‖ ^ 2 := by positivity
  have g1 : L.t * ‖g‖ ^ 2 ≤ L.t * 25 ^ 2 := by gcongr
  rw [real_inner_smul_left, abs_lt] at a
  rw [Rip.wscore, Party.padded, real_inner_smul_right, abs_le]
  constructor <;> nlinarith [a.1, a.2]
theorem wild_le (h : L ∈ lines) {P : Rip.Signs} (hP : ‖P.kc‖ ≤ P.len) (hB : P.len = L.B / √(1 + L.t)) :
    ∫⁻ g, mean (dithered (Rip.wscore L.t P g)) (fun n => ind ¬ |n| ≤ reach L) ∂spherical shells ≤ .ofReal 0.4 := by
  have := shells_prob
  obtain ⟨t0, -⟩ := (Rip.lineFacts h).t
  obtain ⟨b0, -⟩ := (Rip.lineFacts h).B
  have u := Grid.unit_mem
  set k := √(1 + L.t) • P.key with hk
  have nk : ‖k‖ = L.B := by
    rw [hk, norm_smul, norm_key P hP, hB, Real.norm_of_nonneg (sqrt_nonneg _), mul_div_cancel₀ _ (sqrt_pos.2 (by linarith)).ne']
  have one (g : Vec 257) : mean (dithered (Rip.wscore L.t P g)) (fun n => ind ¬ |n| ≤ reach L) ≤
      .ofReal 0.128 + ({g | 2 * L.B ≤ |⟪k, g⟫|}.indicator 1 g + (Set.Ioi 25).indicator 1 ‖g‖) := by
    by_cases a : g ∈ {g | 2 * L.B ≤ |⟪k, g⟫|}
    · rw [Set.indicator_of_mem a]
      exact (mean_ind_le_one ..).trans (le_add_left le_self_add)
    by_cases b : ‖g‖ ∈ Set.Ioi (25 : ℝ)
    · rw [Set.indicator_of_mem b]
      exact (mean_ind_le_one ..).trans (le_add_left le_add_self)
    refine le_add_right (le_trans (mean_ind_mono _ fun n _ w => ?_) (Path.gauss_tail (Grid.three_le (V := s2) (Grid.nine_le (by linarith [Grid.r2_le, Grid.r2_pos]))) _))
    have s := score_le h hB (not_le.1 a) (not_lt.1 b)
    have r := (reach_ge h).trans (mul_le_mul_of_nonneg_right (Int.cast_le.2 (not_le.1 w).le) u.1.le)
    have q : √s2 ≤ 0.0001 := sqrt_le_iff.2 ⟨by norm_num, by unfold s2; nlinarith [pow_le_pow_left₀ u.1.le u.2 2]⟩
    have t := abs_sub_abs_le_abs_sub ((n : ℝ) * unit) (Rip.wscore L.t P g - 2⁻¹ ^ 29)
    have t' := abs_sub (Rip.wscore L.t P g) (2⁻¹ ^ 29)
    rw [abs_mul, abs_of_pos u.1] at t
    rw [Int.cast_abs] at r
    rw [← mul_div_assoc, div_le_iff₀ u.1, ← abs_of_pos u.1, ← abs_mul, abs_of_pos u.1, sub_mul, div_mul_cancel₀ _ u.1.ne']
    norm_num at t t' ⊢
    linarith
  have m : Measurable fun g : Vec 257 => (Set.Ioi (25 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ‖g‖ := (measurable_one.indicator measurableSet_Ioi).comp measurable_norm
  have cheb : stdGaussian (Vec 257) {g | 2 * L.B ≤ |⟪k, g⟫|} ≤ .ofReal 0.25 := by
    have := meas_ge_le_variance_div_sq (IsGaussian.memLp_dual (stdGaussian (Vec 257)) (innerSL ℝ k) 2 (by norm_num)) (c := 2 * L.B) (by linarith)
    rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, nk, show L.B ^ 2 / (2 * L.B) ^ 2 = 0.25 by field_simp; norm_num] at this
    simpa using this
  have far : chiLaw 257 (Set.Ioi 25) ≤ .ofReal 0.01 := by
    have := (Pingo.Scores.Proof.tail_anti (n := 257) (by norm_num) ends_mem.2).trans_eq (end_spec 63).2
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (this.trans (by norm_num [levelAt]))
  refine (lintegral_mono' (spherical_le shells_le) one).trans ?_
  rw [lintegral_smul_measure, spherical_chi, lintegral_add_left measurable_const, lintegral_add_right _ m, lintegral_const, measure_univ, mul_one,
    lintegral_norm (by norm_num) (measurable_one.indicator measurableSet_Ioi), lintegral_indicator_one measurableSet_Ioi, smul_eq_mul]
  refine (mul_le_mul_right (add_le_add_right (add_le_add ((lintegral_indicator_one_le _).trans cheb) far) _) _).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
/-- If an honest proof fails with a chance of at most one half, it can hold with a moderate score. -/
theorem possible_of_fail (h : L ∈ lines) (hk : ‖(Rip.partyAt L x κ c).kc‖ ≤ (Rip.partyAt L x κ c).len) (f : failure L R κ c True ≤ .ofReal (1 / 2)) :
    Possible L R κ c := by
  by_contra none
  have all : 1 ≤ mean (twisting R) fun w => mean (listed κ) fun p => mean (radius p w) fun r => mean (scored L 0 κ r.2 c) fun n =>
      ind (¬ p.1.Proves L w c r.1 n) + ind ¬ |n| ≤ reach L := le_mean _ fun w hw => le_mean _ fun p hp => le_mean _ fun r hr => le_mean _ fun n _ =>
    (ind_pos (by by_contra e; exact none ⟨w, hw, p, hp, r, hr, n, by tauto⟩)).ge.trans (ind_or_le ..)
  rw [← mean_ind_true, failure] at f
  simp only [mean_bind', mean_pure'] at f
  simp only [mean_add, mean_latent, mean_const] at all
  have := all.trans (add_le_add f (wild_le h (P := Rip.partyAt L 0 κ c) hk rfl))
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.one_le_ofReal] at this
  norm_num at this

end Glaze.Game.Joined.Run
