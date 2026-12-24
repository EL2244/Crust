import Ml87.Glaze.Centred.Game.Proof.Figures.FailsGap
-- A copy of `Glaze.Centred.Game.Proof.Figures.Fails` at the constants of ML-DSA-87.
/-! # Honest failure: Chernoff's bound on the gap, with one exponent for all radii -/
noncomputable section
namespace Glaze.Game.Qty.Gap
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest
open Finset hiding image
open Prem (partyAt entryOf radiusOf latentOf failGiven)
open scoped ENNReal RealInnerProductSpace
variable {R : Rotation} {ρ : Row} {κ : Fin 128 → ℤ} {c : Chal}

/-- The part of the gap that is linear in the direction, for the radius `r` and its rounding `p`. -/
def linear (R : Rotation) (ω : R.Word) (k k' : Vec 257) (r p : ℝ) : Vec 257 := p • back R ω k' - r • (R.exact ω).symm k
theorem norm_linear {ω : R.Word} (h : Near R ω) {k k' : Vec 257} (h1 : ‖k'‖ ≤ 0.129) (h2 : ‖k' - k‖ ≤ 2.61 / 10 ^ 6) {r p : ℝ}
    (r0 : 8 ≤ r) (hp : |r - p| ≤ 2⁻¹ ^ 11) : ‖linear R ω k k' r p‖ ≤ 6.299 / 10 ^ 5 + 4.326 / 10 ^ 6 * r := by
  have e : linear R ω k k' r p = p • (back R ω k' - (R.exact ω).symm k') + (R.exact ω).symm (r • (k' - k) - (r - p) • k') := by
    simp only [linear, map_sub, map_smul]; module
  have q := abs_le.1 hp
  have a : ‖p • (back R ω k' - (R.exact ω).symm k')‖ ≤ (r + 2⁻¹ ^ 11) * (1.33 / 10 ^ 5 * 0.129) := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [q.2])]
    exact mul_le_mul (by linarith [q.1]) ((back_near h k').trans (by linarith)) (norm_nonneg _) (by positivity)
  have b : ‖r • (k' - k)‖ ≤ r * (2.61 / 10 ^ 6) := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]; gcongr
  have d : ‖(r - p) • k'‖ ≤ 2⁻¹ ^ 11 * 0.129 := by rw [norm_smul]; exact mul_le_mul hp h1 (norm_nonneg _) (by positivity)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  linarith [norm_sub_le (r • (k' - k)) ((r - p) • k')]

/-- The four parts of the gap. -/
theorem gap_eq (w : Twist R) (k k' u : Vec 257) (r p B x : ℝ) :
    x + B ^ 2 / 2 + 2⁻¹ ^ 29 + p * proved w k' (fun t => round (2 ^ 12 * u t)) =
      ⟪linear R w.word k k' r p, u⟫ - ∑ t, p / 2 ^ 12 * back R w.word k' t * lost u t +
        p / 2 ^ 26 * spill w k' (fun t => round (2 ^ 12 * u t)) + (x - (-⟪k, r • R.exact w.word u⟫ - B ^ 2 / 2 - 2⁻¹ ^ 29)) := by
  have a : ⟪back R w.word k', real fun t => round (2 ^ 12 * u t)⟫ = 2 ^ 12 * ⟪back R w.word k', u⟫ - ∑ t, back R w.word k' t * lost u t := by
    simp only [inner_vec, dotProduct, real, lost, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by ring
  simp only [proved, a, linear, inner_sub_left, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm, mul_assoc, ← mul_sum]
  ring

/-- One side of the gap, given direction and radius. -/
theorem side_point (ω : R.Word) (s s' : ZMod 32) {k' : Vec 257} (h1 : ‖k'‖ ≤ 0.129) {a : Fin 257 → ℤ} (ha : ∑ t, a t ^ 2 ≤ 4101 ^ 2)
    (θ y p l : ℝ) : mean (Common.unif _) (fun z => mean (dithered θ) fun n =>
      .ofReal (exp (y + l * (p / 2 ^ 26 * spill (R := R) ⟨ω, z, s, s'⟩ k' a) + l * (n * unit - (θ - 2⁻¹ ^ 29))))) ≤
    .ofReal (exp (y + (l * p * (0.129 * 4101 / 2 ^ 26)) ^ 2 / 8 + (0.003 + l ^ 2 * (3.7253 / 10 ^ 9) / 2))) := by
  simp only [exp_add _ (l * _), ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_mul (mul_pos (exp_pos _) (exp_pos _)).le, mean_mul,
    mean_mul_const]
  rw [exp_add (y + _), exp_add y, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (mul_le_mul_right ?_ _) (mean_dithered θ l)
  have e (z) : l * (p / 2 ^ 26 * spill (R := R) ⟨ω, z, s, s'⟩ k' a) =
      ∑ i, ∑ t, l * p / 2 ^ 26 * (k' i * a t) * Pingo.Squares.err (2 ^ 26) (R.computed ω i t) (z i t) := by
    simp only [spill, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring
  simp only [e]
  refine (mean_coins _ _).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by norm_num))))
  have a2 : ∑ t, (a t : ℝ) ^ 2 ≤ 4101 ^ 2 := by exact_mod_cast ha
  have k2 : ∑ i, k' i ^ 2 ≤ 0.129 ^ 2 := (EuclideanSpace.real_norm_sq_eq k').ge.trans (pow_le_pow_left₀ (norm_nonneg k') h1 2)
  simp only [mul_pow _ (k' _ * _), mul_pow (k' _), ← mul_sum, ← sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul k2 a2 (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)) (sq_nonneg _)).trans_eq ?_
  ring

/-- One side of the gap, given the radius. -/
theorem side_radius (hS : SphereMgf) (hR : RoundingMgf) {ω : R.Word} (h : Near R ω) {k k' : Vec 257} (h1 : ‖k'‖ ≤ 0.129)
    (h2 : ‖k' - k‖ ≤ 2.61 / 10 ^ 6) {r p l : ℝ} (r0 : 8 ≤ r) (r1 : r ≤ 25) (hp : |r - p| ≤ 2⁻¹ ^ 11) (hl : |l| = 54000) :
    ∫⁻ u, .ofReal (exp (l * (⟪linear R ω k k' r p, u⟫ - ∑ t, p / 2 ^ 12 * back R ω k' t * lost u t) - 54000 * 0.0035997 +
      (l * p * (0.129 * 4101 / 2 ^ 26)) ^ 2 / 8 + (0.003 + l ^ 2 * (3.7253 / 10 ^ 9) / 2))) ∂sphereLaw 257 ≤
    .ofReal (exp (-183)) * .ofReal (exp ((1 - 0.8 ^ 2) * r ^ 2 / 2)) := by
  have q := abs_le.1 hp
  have l2 : l ^ 2 = 54000 ^ 2 := by rw [← sq_abs, hl]
  have p0 : 0 ≤ p := by linarith [q.2]
  have p1 : p ≤ r + 2⁻¹ ^ 11 := by linarith [q.1]
  let y : Vec 257 := (-(20 / 19 * l * p / 2 ^ 12)) • back R ω k'
  have y1 : ‖y‖ ≤ 1.7903 * (r + 2⁻¹ ^ 11) := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, hl, abs_of_nonneg p0, abs_of_pos (by norm_num),
      abs_of_pos (by norm_num)]
    nlinarith [mul_le_mul p1 ((norm_back h k').trans (mul_le_mul_of_nonneg_left h1 (by norm_num))) (norm_nonneg _) (by linarith)]
  have v1 : ‖(20 * l) • linear R ω k k' r p‖ ≤ 20 * 54000 * (6.299 / 10 ^ 5 + 4.326 / 10 ^ 6 * r) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hl, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_linear h h1 h2 r0 hp) (by norm_num)
  have key := lintegral_exp_add (sphereLaw 257) (f := fun u => l * ⟪linear R ω k k' r p, u⟫)
    (g := fun u => -(l * ∑ t, p / 2 ^ 12 * back R ω k' t * lost u t)) (by fun_prop)
    (-(54000 * 0.0035997) + (l * p * (0.129 * 4101 / 2 ^ 26)) ^ 2 / 8 + (0.003 + l ^ 2 * (3.7253 / 10 ^ 9) / 2))
    (le_of_eq_of_le (lintegral_congr fun u => by rw [real_inner_smul_left, mul_assoc]) (lintegral_sphere hS ((20 * l) • linear R ω k k' r p)))
    (le_of_eq_of_le (lintegral_congr fun u => by
      congr 2
      simp only [y, PiLp.smul_apply, smul_eq_mul, mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun t _ => by ring) (lintegral_lost hR y (y1.trans (by linarith))))
  refine (le_of_eq_of_le (lintegral_congr fun u => by congr 2; ring) key).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  have y2 := pow_le_pow_left₀ (norm_nonneg _) y1 2
  have v2 := pow_le_pow_left₀ (norm_nonneg _) v1 2
  have p2 := pow_le_pow_left₀ p0 p1 2
  rw [mul_pow, mul_pow, l2]
  nlinarith [sq_nonneg (r - 21)]

theorem mean_lintegral_le {α X : Type} [Fintype α] [MeasurableSpace X] (p : PMF α) (μ : Measure X) (F : α → X → ℝ≥0∞) :
    mean p (fun a => ∫⁻ x, F a x ∂μ) ≤ ∫⁻ x, mean p (F · x) ∂μ := by
  simp only [mean, tsum_fintype]
  induction (univ : Finset α) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [sum_insert ha]; exact (add_le_add (lintegral_const_mul_le _ _) ih).trans (le_lintegral_add _ _)
theorem lintegral_ind_le {X : Type} [MeasurableSpace X] (μ : Measure X) (E : X → Prop) : ∫⁻ x, ind (E x) ∂μ ≤ μ {x | E x} :=
  le_of_eq_of_le (lintegral_congr fun x => by simp only [ind, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]) (lintegral_indicator_one_le _)
theorem ind_le_sides {E : Prop} {x : ℝ} (h : |x| ≤ 0.0035997 → E) :
    ind (¬ E) ≤ .ofReal (exp (54000 * x - 54000 * 0.0035997)) + .ofReal (exp (-54000 * x - 54000 * 0.0035997)) := by
  by_cases e : E
  · rw [ind_neg (not_not.2 e)]; exact zero_le
  rw [ind_pos e]
  rcases lt_abs.1 (not_le.1 (mt h e)) with a | a
  · exact le_add_right (ENNReal.one_le_ofReal.2 (one_le_exp (by linarith)))
  · exact le_add_left (ENNReal.one_le_ofReal.2 (one_le_exp (by linarith)))

/-- The chance of failure, given word, shell and radius. -/
theorem given_radius (hS : SphereMgf) (hR : RoundingMgf) (hL : LongRare) (hN : NormRare) (T : Tables) (h : ρ ∈ rows) (short : Short κ)
    (room : ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ ρ.b ^ 2) {ω : R.Word} (near : Near R ω) (s s' : ZMod 32) (j : ZMod 32 × ZMod 32)
    {r : ℝ} (hr : r ∈ Set.Ico (endAt (shell (j.1 + s) (j.2 + s'))) (endAt (shell (j.1 + s) (j.2 + s') + 1))) :
    ∫⁻ u, mean (Common.unif _) (fun z => mean (dithered ((partyAt ρ 0 κ c).padded (latentOf (R := R) ⟨ω, z, s, s'⟩ (u, r)))) fun n =>
      ind ¬ (entryOf κ j (u, r)).Proves ρ (R := R) ⟨ω, z, s, s'⟩ c (radiusOf (u, r)) n) ∂sphereLaw 257 ≤
    2 ^ (-185.2 : ℝ) + 2⁻¹ ^ 180 + 2 * .ofReal (exp (-183)) * .ofReal (exp ((1 - 0.8 ^ 2) * r ^ 2 / 2)) := by
  obtain ⟨k1, k2⟩ := cutKey_norm h room
  replace k1 := k1.trans (scaled h).B.2
  obtain ⟨r0, r1⟩ := ends_le (Prem.shell_lt (j.1 + s) (j.2 + s'))
  set p : ℝ := round (2 ^ 10 * r) / 2 ^ 10 with hp
  have q : |r - p| ≤ 2⁻¹ ^ 11 := by
    have := abs_le.1 (show |2 ^ 10 * r - round (2 ^ 10 * r)| ≤ 1 / 2 from abs_sub_round _)
    rw [hp]
    generalize round (2 ^ 10 * r) = x at this ⊢
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  let F (l : ℝ) (u : Vec 257) : ℝ≥0∞ := .ofReal (exp (l * (⟪linear R ω (partyAt ρ 0 κ c).key (cutKey ρ κ c) r p, u⟫ -
    ∑ t, p / 2 ^ 12 * back R ω (cutKey ρ κ c) t * lost u t) - 54000 * 0.0035997 +
      (l * p * (0.129 * 4101 / 2 ^ 26)) ^ 2 / 8 + (0.003 + l ^ 2 * (3.7253 / 10 ^ 9) / 2)))
  have mF (l : ℝ) : Measurable (F l) := by
    have := measurable_lost ((p / 2 ^ 12) • back R ω (cutKey ρ κ c))
    exact ((((Measurable.sub (by fun_prop) this).const_mul l).sub_const _).add_const _ |>.add_const _).exp.ennreal_ofReal
  have side (l : ℝ) (hl : |l| = 54000) := side_radius hS hR near k1 k2 (r0.trans hr.1) (hr.2.le.trans r1) q hl
  calc _ ≤ ∫⁻ u, ind (∃ t, 3280 < |round (2 ^ 12 * u t)|) + (ind (4101 ^ 2 < ∑ t, round (2 ^ 12 * u t) ^ 2) + (F 54000 u + F (-54000) u))
        ∂sphereLaw 257 := by
        refine lintegral_mono fun u => ?_
        by_cases a : ∃ t, 3280 < |round (2 ^ 12 * u t)|
        · exact le_add_right ((mean_le_one _ fun _ => mean_ind_le_one ..).trans (ind_pos a).ge)
        by_cases b : 4101 ^ 2 < ∑ t, round (2 ^ 12 * u t) ^ 2
        · exact le_add_left (le_add_right ((mean_le_one _ fun _ => mean_ind_le_one ..).trans (ind_pos b).ge))
        refine le_add_left (le_add_left ((mean_mono _ fun z _ => mean_mono _ fun n _ => ind_le_sides
          (proves_of_gap T h short room (w := ⟨ω, z, s, s'⟩) near (entryOf κ j (u, r)) rfl (fun t => not_lt.1 fun x => a ⟨t, x⟩)
            (not_lt.1 b) hr n)).trans ?_))
        simp only [mean_add]
        let θ := -⟪(partyAt ρ 0 κ c).key, r • R.exact ω u⟫ - ρ.B ^ 2 / 2
        refine add_le_add (le_of_eq_of_le ?_ (side_point ω s s' k1 (not_lt.1 b) θ _ p _))
          (le_of_eq_of_le ?_ (side_point ω s s' k1 (not_lt.1 b) θ _ p _)) <;>
        · refine congrArg _ (funext fun z => congrArg (mean (dithered θ)) (funext fun n => congrArg _ (congrArg _ ?_)))
          rw [show (entryOf κ j (u, r)).a = fun t => round (2 ^ 12 * u t) from rfl, gap_eq _ (partyAt ρ 0 κ c).key _ u r, ← hp]
          ring
    _ ≤ _ := by
        have m1 : Measurable fun u : Vec 257 => ind (4101 ^ 2 < ∑ t, round (2 ^ 12 * u t) ^ 2) :=
          (measurable_of_countable fun a : Fin 257 → ℤ => ind (4101 ^ 2 < ∑ t, a t ^ 2)).comp Prem.measurable_direction
        rw [lintegral_add_right _ (m1.fun_add ((mF _).fun_add (mF _))), lintegral_add_left m1, lintegral_add_left (mF _), add_assoc, mul_assoc, two_mul]
        exact add_le_add ((lintegral_ind_le _ _).trans hL) (add_le_add ((lintegral_ind_le _ _).trans hN)
          (add_le_add (side _ (by norm_num)) (side _ (by norm_num))))

theorem mean_within (s s' : ZMod 32) (H : ℝ → ℝ≥0∞) :
    mean (Common.unif (ZMod 32 × ZMod 32)) (fun j => ∫⁻ r, H r ∂within (shell (j.1 + s) (j.2 + s'))) = ∫⁻ r, H r ∂shells := by
  rw [shells, lintegral_finsetSum_measure]
  refine (mean_unif_equiv (Equiv.addRight (s, s')) fun j => ∫⁻ r, H r ∂within (shell j.1 j.2)).trans ?_
  simp only [mean_unif, lintegral_smul_measure, smul_eq_mul, ← mul_sum, Fintype.card_prod, ZMod.card]
  rw [div_eq_mul_inv, mul_comm]; norm_num
theorem lintegral_shells (H : ℝ → ℝ≥0∞) : ∫⁻ r, H r ∂shells ≤ .ofReal 1.001 * ∫⁻ r, H r ∂chiLaw 257 := by
  have a : (2 : ℝ) ^ (-67.9 : ℝ) ≤ 0.001 := (rpow_le_rpow_of_exponent_le one_le_two (z := -(10 : ℕ)) (by norm_num)).trans (by
    rw [rpow_neg zero_le_two, rpow_natCast]; norm_num)
  rw [Prem.shells_eq, lintegral_add_measure, show (1.001 : ℝ) = 1 + 0.001 by norm_num, ENNReal.ofReal_add zero_le_one (by norm_num),
    ENNReal.ofReal_one, add_mul, one_mul]
  refine add_le_add (lintegral_mono' Prem.inner_le le_rfl) ((lintegral_mono' Prem.extra_le le_rfl).trans ?_)
  rw [lintegral_smul_measure, smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal a) _
theorem two_rpow_le {x : ℝ} (k : ℕ) (h : x ≤ -k) : (2 : ℝ≥0∞) ^ x ≤ .ofReal (2⁻¹ ^ k) := by
  refine (ENNReal.rpow_le_rpow_of_exponent_le one_le_two h).trans_eq ?_
  rw [ENNReal.rpow_neg, ENNReal.rpow_natCast, ENNReal.inv_pow, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat]

theorem near_le : (2 : ℝ≥0∞) ^ (-169.9 : ℝ) ≤ .ofReal (0.6 * 2⁻¹ ^ 169) := by
  rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos two_pos, show (-169.9 : ℝ) = -0.9 + -(169 : ℕ) by norm_num, rpow_add two_pos,
    rpow_neg zero_le_two (169 : ℕ), rpow_natCast, inv_pow]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) ?_) (by positivity))
  rw [← rpow_natCast, ← rpow_mul zero_le_two, show (-0.9 * (10 : ℕ) : ℝ) = -(9 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
  norm_num
set_option exponentiation.threshold 300 in
theorem figure : 2 * exp (-183) * (1.001 * 0.8⁻¹ ^ (256 + 1)) ≤ 2⁻¹ ^ 180 := by
  have : exp (-183) ≤ 2.7182818283⁻¹ ^ 183 := by
    rw [exp_neg, inv_pow, show (183 : ℝ) = (183 : ℕ) by norm_num, ← exp_one_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this zero_le_two) (by positivity)).trans ?_
  norm_num

/-- **An honest proof rarely fails.** -/
theorem _root_.Glaze.Game.Qty.fails_of (hR : RoundingMgf) (hS : SphereMgf) (hL : LongRare) (hN : NormRare) (T : Tables) : Fails := by
  intro R hH ρ h κ c short _ room
  have b : (2 : ℝ) ^ (-16.2 : ℝ) ≤ 1.33 / 10 ^ 5 := le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) (by
    rw [← rpow_natCast, ← rpow_mul zero_le_two, show (-16.2 * (5 : ℕ) : ℝ) = -(81 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
    norm_num)
  have one (w : Twist R) : failGiven ρ κ w c ≤ 1 := mean_le_one _ fun j => by
    have := Prem.within_prob (Prem.shell_lt (j.1 + w.shift) (j.2 + w.shift'))
    exact (lintegral_mono fun z => mean_ind_le_one ..).trans_eq (by rw [lintegral_one, Prem.source, measure_univ])
  rw [Prem.failure_eq, Rotation.twist]
  simp only [mean_bind', mean_pure']
  refine (mean_le_add_bad _ (g' := fun _ => 2 ^ (-185.2 : ℝ) + 2⁻¹ ^ 180 + .ofReal (2⁻¹ ^ 180))
    (B := fun ω => ∃ y, 2 ^ (-16.2 : ℝ) * ‖y‖ < ‖R.mean ω y - R.exact ω y‖)
    (fun ω => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => one _) fun ω _ good => ?_).trans ?_
  · have near : Near R ω := fun y => (not_lt.1 fun x => good ⟨y, x⟩).trans (mul_le_mul_of_nonneg_right b (norm_nonneg y))
    rw [mean_comm]
    refine mean_le _ fun s _ => ?_
    rw [mean_comm]
    refine mean_le _ fun s' _ => ?_
    simp only [failGiven]
    rw [mean_comm]
    let H (r : ℝ) : ℝ≥0∞ := .ofReal (exp ((1 - 0.8 ^ 2) * r ^ 2 / 2))
    refine (mean_mono _ (g' := fun j => 2 ^ (-185.2 : ℝ) + 2⁻¹ ^ 180 +
      2 * .ofReal (exp (-183)) * ∫⁻ r, H r ∂within (shell (j.1 + s) (j.2 + s'))) fun j _ => ?_).trans ?_
    · have := Prem.within_prob (Prem.shell_lt (j.1 + s) (j.2 + s'))
      refine (mean_lintegral_le _ ((sphereLaw 257).prod (within (shell (j.1 + s) (j.2 + s')))) _).trans ?_
      rw [← lintegral_prod_swap]
      refine (lintegral_prod_le _).trans ((lintegral_mono_ae (μ := within _) ((ae_cond_mem measurableSet_Ico).mono fun r hr =>
        given_radius hS hR hL hN T h short room near s s' j hr)).trans_eq ?_)
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul' _ _ (by finiteness), measure_univ, mul_one]
    · rw [mean_add, mean_const, mean_mul, mean_within]
      refine add_le_add_right ((mul_le_mul_right (lintegral_shells H) _).trans ?_) _
      rw [Prem.chi_moment 256 (by norm_num), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal figure
  · rw [mean_const, mean_ind]
    have e : (2⁻¹ : ℝ≥0∞) ^ 180 = .ofReal (2⁻¹ ^ 180) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    refine (add_le_add (add_le_add_left (add_le_add (two_rpow_le 185 (by norm_num)) e.le) _) (hH.near.trans near_le)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end Glaze.Game.Qty.Gap
