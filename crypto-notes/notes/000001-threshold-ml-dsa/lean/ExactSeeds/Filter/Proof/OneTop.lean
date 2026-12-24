import ExactSeeds.Filter.Proof.One
import ExactSeeds.Proof.GameTheta
/-! # One message: the parts join -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset ExactSeeds.Proof
open Common hiding law
open Common.Regularity (fine)
open Online (Setting)
open LowerBounds.Exact (law Plain fixedHash cAt law_bind law_pure law_map)
open scoped BigOperators ENNReal
attribute [local irreducible] Banded doubt tops sampleInBall scale leakW leakY

theorem mean_ite_eq {α : Type} (p : PMF α) (z : α) (U V : ℝ≥0∞) : mean p (fun y => if y = z then U else V) = p z * U + (1 - p z) * V := by
  have s := mean_ind_add_not p (· = z)
  rw [mean_ind_eq] at s
  rw [← ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top p z) ((add_comm _ _).trans s), ← mean_ind_eq, ← mean_mul_const, ← mean_mul_const, ← mean_add]
  exact congrArg _ (funext fun y => by by_cases h : y = z <;> simp [h])
theorem toReal_some' {α : Type} (p : Plain (Option α)) : ((law p).toOuterMeasure {o | o ≠ none}).toReal = 1 - LowerBounds.Exact.pr p none := by
  have := congrArg ENNReal.toReal (some_add_none (law p))
  rw [ENNReal.toReal_add (event_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at this
  exact eq_sub_of_add_eq this
theorem given_getD {α : Type} (p : PMF (Option α)) (h : p.toOuterMeasure {o | o ≠ none} ≠ 0) (b v : α) :
    ((·.getD b) <$> given p (· ≠ none)) v = p (some v) * (p.toOuterMeasure {o | o ≠ none})⁻¹ := by
  rw [← mean_ind_eq, mean_map', mean_congr _ (g' := fun o => ind (o = some v)) fun o ho => ?_, mean_ind_eq, given_apply h,
    if_pos (Option.some_ne_none v)]
  obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 (given_passes h ho)
  simp
theorem lack_le {p a k e r N θ : ℝ} (p0 : 0 ≤ p) (a1 : a ≤ 0.195356) (k0 : 0.671 ≤ k) (e0 : 0 ≤ e) (hp : p ≤ a + e) (N0 : 0 < N) (hN : N ≤ θ * (k - a))
    (hr : r * p ≤ k) (h : (1 ≤ r ∧ r * p ≤ a) ∨ (r ≤ 1 ∧ a ≤ r * p)) :
    (ENNReal.ofReal k)⁻¹ - .ofReal (r / k) ≤ .ofReal (max (1 - r) 0 / k) ∧ max (1 - r) 0 / k * p + max (1 - θ * ((1 - r / k * p) / N) * k) 0 ≤ 4 * e := by
  have k1 : 0 < k := by linarith
  have ka : 0 < k - a := by linarith
  have two : (k - r * p) / (k - a) ≤ θ * ((1 - r / k * p) / N) * k := by
    rw [show θ * ((1 - r / k * p) / N) * k = θ * (k - r * p) / N by field_simp, div_le_div_iff₀ ka N0]
    nlinarith [mul_le_mul_of_nonneg_left hN (sub_nonneg.2 hr)]
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.ofReal_inv_of_pos k1, tsub_le_iff_right]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    rw [← add_div, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [le_max_left (1 - r) 0]) k1.le
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : 1 ≤ (k - r * p) / (k - a) := (one_le_div ka).2 (by linarith)
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; simp [e0]
  · have u : (1 - r) / k * p ≤ 1.5 * e := by
      rw [div_mul_eq_mul_div, div_le_iff₀ k1]; nlinarith
    have v : 1 - 2.5 * e ≤ (k - r * p) / (k - a) := by
      rw [le_div_iff₀ ka]; nlinarith [mul_le_mul_of_nonneg_right h1 p0]
    rw [max_eq_left (sub_nonneg.2 h1)]
    linarith [max_le (show 1 - θ * ((1 - r / k * p) / N) * k ≤ 2.5 * e by linarith) (by linarith : 0 ≤ 2.5 * e)]

variable (H : Bytes → Out) {S : Setting} {ρ : Row} (A : Mat) (s : Pair) (mu : Bytes) (named : Named S.f) (n : ℕ) (F : Fit S ρ)
/-- The masses of the views of a stock pass. -/
def passMass (v : View) : ℝ≥0∞ := mean (law (Stock.attempt (fixedHash H) 55 A s mu)) fun o =>
  o.elim 0 fun σ => law (accepted (fixedHash H) S A (image A s) named σ) v
theorem tsum_passMass : ∑' v, passMass H A s mu named v = .ofReal (1 - LowerBounds.Exact.pr (Stock.attempt (fixedHash H) 55 A s mu) none) := by
  rw [← One.toReal_some, ENNReal.ofReal_toReal (mean_ne_top _ (One.elim_le_one zero_le_one fun _ => le_rfl))]
  simp only [passMass, mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun o => ?_
  rw [ENNReal.tsum_mul_left]
  cases o <;> simp
theorem passMass_not {v : View} (h : ¬ Acc v) : passMass H A s mu named v = 0 := by
  refine (mean_congr _ fun o _ => ?_).trans (mean_const _ 0)
  rcases o with _ | σ
  · rfl
  · rw [Option.elim_some, law_accepted, ← mean_ind_eq, mean_map, mean_ind_eq_zero]
    exact fun m _ e => h (e ▸ Option.some_ne_none σ)
include F
theorem real_scaled (v : View) : mean (realDraw A) (fun z => ind (Stays S.σ ρ z)) * realView H S ρ A s mu named v =
    mass (gated (realDraw A)) (fun z => Stays S.σ ρ z.1) (keyView S named H A s mu) v := by
  have e (g : Vec 5 ℤ → ℝ≥0∞) : mean (nonce 5) (fun y => ind (Stays S.σ ρ (y, A.app (modq y))) * g y) =
      .ofReal ((1 - 2 * ρ.r / 1048576) ^ (5 * 256)) * mean (short ρ.r 5) fun y => ind (Kept S.σ.low ρ.r (A.app (modq y))) * g y := by
    rw [← short_scaled F.radius]
    simp only [Stays, F.both, forall_const, ind_and, mul_assoc]
  have one := e fun _ => 1
  simp only [mul_one] at one
  rw [mass, mean_gated, realDraw, mean_map', mean_map', one, mul_assoc, realView, ← mean_ind_eq, mean_bind, mean_ind, given_scaled, ← e]
  simp only [law_plain, mean_map, mean_mul]
theorem refusing_none : LowerBounds.Exact.pr (refusing (fixedHash H) S ρ (image A s) mu named) none ≤ 0.7622 := by
  have := (total_between (image A s) named H mu F).1
  linarith [F.stays, a0_lt]
omit F in
theorem some_ne_zero {α : Type} {p : Plain (Option α)} (h : LowerBounds.Exact.pr p none < 1) : (law p).toOuterMeasure {o | o ≠ none} ≠ 0 := fun z => by
  have := toReal_some' p
  rw [z, ENNReal.toReal_zero] at this; linarith
/-- The simulated attempt asks with chance `z = 1/(ϰ G(1 - a))`. Its masses are `z G(1 - p)` times those of a stock pass, and a share of those of step 2. -/
theorem ideal_apply : ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ z * (stays S.σ ρ * ∑ j ∈ range (n + 2), (1 - One.passRate H (image A s) mu) ^ j) = 1 ∧ ∀ v,
    let b := LowerBounds.Exact.pr (Stock.attempt (fixedHash H) 55 A s mu) none
    idealView H S ρ (n + 1) A s mu named v = .ofReal (z * ∑ j ∈ range (n + 2), b ^ j) * passMass H A s mu named v +
      .ofReal ((1 - z * (1 - b ^ (n + 2))) / (2 * (1 - LowerBounds.Exact.pr (refusing (fixedHash H) S ρ (image A s) mu named) none))) *
        nought S ρ (image A s) named H mu v := by
  have h1 := some_ne_zero ((thinned_none H (image A s) mu n F.base).trans_lt (by norm_num))
  have r1 := (refusing_none H A s mu named F).trans_lt (by norm_num : (0.7622 : ℝ) < 1)
  let ζ := given (law (thinned (fixedHash H) S ρ coin (n + 1) (image A s) mu)) (· ≠ none) (some true)
  have z1 : ζ.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
  refine ⟨ζ.toReal, ENNReal.toReal_nonneg, z1, ?_, fun v => ?_⟩
  · have t := thinned_none H (image A s) mu n F.base
    have e := thinned_some H (image A s) mu n F.base
    simp only [ζ]
    rw [given_apply h1, if_pos (Option.some_ne_none _), ENNReal.toReal_mul, ENNReal.toReal_inv, toReal_some',
      show (law _ _).toReal = _ from thinned_true H S ρ (image A s) mu coin n, mul_right_comm, ← e, mul_inv_cancel₀ (by linarith)]
  intro b
  have b0 : 0 ≤ b := LowerBounds.Exact.pr_nonneg _ _
  have bp : 0 ≤ 1 - b ^ (n + 2) := sub_nonneg.2 (pow_le_one₀ b0 (LowerBounds.Exact.pr_le_one _ _))
  have eb : law (Stock.attempt (fixedHash H) 55 A s mu) none = .ofReal b := (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
  have eF := given_getD _ (some_ne_zero r1) (0, Outcome.refusedW) v
  have two : law (refusing (fixedHash H) S ρ (image A s) mu named) (some v) * ((law (refusing (fixedHash H) S ρ (image A s) mu named)).toOuterMeasure
      {o | o ≠ none})⁻¹ = .ofReal (2 * (1 - LowerBounds.Exact.pr (refusing (fixedHash H) S ρ (image A s) mu named) none))⁻¹ * nought S ρ (image A s) named H mu v := by
    rw [nought_eq, ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_mul zero_le_two, ← toReal_some', ENNReal.ofReal_toReal (event_ne_top _ _),
      ENNReal.ofReal_ofNat, ENNReal.mul_inv (by simp) (by simp), mul_mul_mul_comm, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul, mul_comm]
  rw [two] at eF
  have ev (P : PMF View) : P v = mean P fun u => ind (u = v) := (mean_ind_eq _ _).symm
  have U : ((law (stockSigner H (n + 1) A s mu)).bind fun o => o.elim ((·.getD (0, Outcome.refusedW)) <$>
      given (law (refusing (fixedHash H) S ρ (image A s) mu named)) (· ≠ none)) fun σ => law (accepted (fixedHash H) S A (image A s) named σ)) v =
      .ofReal (b ^ (n + 2)) * (.ofReal (2 * (1 - LowerBounds.Exact.pr (refusing (fixedHash H) S ρ (image A s) mu named) none))⁻¹ *
        nought S ρ (image A s) named H mu v) + .ofReal (∑ j ∈ range (n + 2), b ^ j) * passMass H A s mu named v := by
    rw [ENNReal.ofReal_pow b0, ENNReal.ofReal_sum_of_nonneg fun _ _ => pow_nonneg b0 _, ← eF]
    simp only [ENNReal.ofReal_pow b0, ← eb]
    rw [passMass, ← One.mean_first, PMF.bind_apply]
    exact tsum_congr fun o => by cases o <;> rfl
  have e : idealView H S ρ (n + 1) A s mu named v = _ := (PMF.bind_apply _ _ _).trans ((tsum_congr fun z => congrArg _ (by
    split_ifs
    · exact U
    · exact (congrFun (congrArg _ (PMF.pure_bind _ _)) v).trans eF)).trans (mean_ite_eq _ (some true) _ _))
  rw [e, show given _ _ _ = ENNReal.ofReal ζ.toReal from (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, mul_add, add_comm (_ * _), add_assoc, ← mul_assoc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg b0 _)) (sub_nonneg.2 z1),
    ← ENNReal.ofReal_mul (add_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg b0 _)) (sub_nonneg.2 z1))]
  congr 3
  ring

variable {H s} {Λ : ℝ} (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4)
include k1 k2 in
theorem under (typ : 𝔼 a, Phi S.σ ρ s (cAt H mu a) ≤ 256 * Λ) : ∃ R' : View → ℝ≥0∞, (∀ v, R' v ≤ realView H S ρ A s mu named v) ∧
    1 ≤ ∑' v, R' v + .ofReal (2 * fine A + 3 * wide S.B A) ∧
    ∑' v, R' v ^ (256 : ℝ) / idealView H S ρ (n + 1) A s mu named v ^ (255 : ℝ) ≤ .ofReal (theta S ^ 256 * Real.exp (256 * Λ)) := by
  obtain ⟨z, z0, z1, hz, hI⟩ := ideal_apply H A s mu named n F
  have k0 := stays_pos F.base
  have θ1 : 1 ≤ theta S := le_add_of_nonneg_right (div_nonneg (delta_nonneg _) zero_le_two)
  have f0 : 0 ≤ fine A := Common.Regularity.Main.meanFine.1 _
  have w0 : 0 ≤ wide S.B A := Terms.wide_nonneg _ _
  have b0 := LowerBounds.Exact.pr_nonneg (Stock.attempt (fixedHash H) 55 A s mu) none
  have b1 := LowerBounds.Exact.pr_le_one (Stock.attempt (fixedHash H) 55 A s mu) none
  have rate := One.stock_rate H A s mu k1 k2
  have N0 := refusing_none H A s mu named F
  have hN := (total_between (image A s) named H mu F).2
  have T := tsum_passMass H A s mu named
  generalize LowerBounds.Exact.pr (Stock.attempt (fixedHash H) 55 A s mu) none = b at *
  have geo := mul_neg_geom_sum b (n + 2)
  have G0 : 0 ≤ ∑ j ∈ range (n + 2), b ^ j := sum_nonneg fun _ _ => pow_nonneg b0 _
  have e : z * (∑ j ∈ range (n + 2), b ^ j) * stays S.σ ρ / stays S.σ ρ = z * ∑ j ∈ range (n + 2), b ^ j := mul_div_cancel_right₀ _ k0.ne'
  obtain ⟨l1, l2⟩ := lack_le (p := 1 - b) (r := z * (∑ j ∈ range (n + 2), b ^ j) * stays S.σ ρ) (sub_nonneg.2 b1) ((rate_le H _ mu).trans a0_lt.le) F.stays
    (div_nonneg f0 zero_le_two) rate (by linarith) hN (by
      rw [mul_right_comm, mul_assoc z, mul_comm _ (1 - b), geo]
      exact mul_le_of_le_one_left k0.le (mul_le_one₀ z1 (sub_nonneg.2 (pow_le_one₀ b0 b1)) (sub_le_self _ (pow_nonneg b0 _))))
    (LowerBounds.Exact.between (a := One.passRate H (image A s) mu) (sub_nonneg.2 b1) (sub_le_self _ b0) (LowerBounds.Exact.Pr'_range _).1 (LowerBounds.Exact.Pr'_range _).2 (n + 1) (by
      rw [sub_sub_cancel, mul_assoc, mul_right_comm]; exact (congrArg (· * _) hz).trans (one_mul _)))
  rw [e] at l1 l2
  rw [show z * (∑ j ∈ range (n + 2), b ^ j) * (1 - b) = z * (1 - b ^ (n + 2)) by rw [← geo]; ring] at l2
  refine (moment (realView H S ρ A s mu named) (idealView H S ρ (n + 1) A s mu named) Acc _
    (mass (gated middleDraw) (fun z => Stays S.σ ρ z.1) (keyView S named H A s mu)) _ (passMass H A s mu named)
    (fun v => .ofReal (factor S ρ H s mu v)) (θ := .ofReal (theta S)) (e := .ofReal (2 * fine A)) (ENNReal.ofReal_pos.2 k0).ne' ENNReal.ofReal_ne_top
    (ENNReal.one_le_ofReal.2 θ1) (real_scaled H A s mu named F) ((ofReal_pr _ _).trans_le (wide_stays F.radius S A))
    (fun v h => ⟨accepted_le S named H A mu F.both k1 k2 h, by rw [hI, nought_acc _ _ _ _ _ _ h, mul_zero, add_zero]⟩)
    (fun v h => ⟨middle_le named H A mu F k1 k2 h, by rw [hI, passMass_not _ _ _ _ _ h, mul_zero, zero_add],
      ENNReal.one_le_ofReal.2 (one_le_factor H mu F v)⟩) ?_ ?_ (fun v => ne_top_of_le_ne_top (T ▸ ENNReal.ofReal_ne_top) (ENNReal.le_tsum v))
    (fun v => ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one ..)) ?_ (moment_le (image A s) named H mu F)).elim fun R' ⟨h1, h2, h3⟩ => ?_
  rotate_right
  · refine ⟨R', h1, h2.trans (add_le_add_right ?_ _), h3.trans ?_⟩
    · rw [← ENNReal.ofReal_div_of_pos k0, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (mul_nonneg zero_le_two (div_nonneg w0 k0.le)) (mul_nonneg zero_le_two f0), add_comm]
      refine ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _)
      rw [← mul_div_assoc, div_le_iff₀ k0]; nlinarith [F.stays]
    · rw [ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans θ1) _), ENNReal.ofReal_pow (zero_le_one.trans θ1)]
      refine mul_le_mul_right ?_ _
      obtain ⟨a0, a1, b0, b1⟩ := rates_lt F.base
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (expect_nonneg fun _ _ => phi_nonneg F.delta a0 a1 b0 b1 _ _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (256 * Λ)])
  · let R₀ := mass (gated (realDraw A)) (fun z => Stays S.σ ρ z.1) (keyView S named H A s mu)
    let M₀ := mass (gated middleDraw) (fun z => Stays S.σ ρ z.1) (keyView S named H A s mu)
    have w := wide_views (S := S) (t := image A s) (c := cAt H mu) (named := named) (eY := One.shiftY H s mu) (sig := One.sigOn H A s mu) F.radius A
      (eW := One.shiftW H s mu) (fun _ => abs_shift _ k2) (fun v => ind (¬ Acc v ∧ M₀ v ≤ R₀ v)) (fun _ => ind_le_one _) fun v h => ind_neg fun c => c.1 h
    rw [← tsum_mass _ _ _ fun v => ind (¬ Acc v ∧ M₀ v ≤ R₀ v), ← tsum_mass _ _ _ fun v => ind (¬ Acc v ∧ M₀ v ≤ R₀ v)] at w
    have fin : ∑' v, ind (¬ Acc v ∧ M₀ v ≤ R₀ v) * M₀ v ≠ ⊤ := by
      rw [tsum_mass]; exact mean_ne_top _ fun _ => mul_le_one' (ind_le_one _) (ind_le_one _)
    refine (ENNReal.add_le_add_iff_left fin).1 (le_trans (le_of_eq ?_) w)
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun v => ?_
    by_cases h : M₀ v ≤ R₀ v
    · rw [ind_and, ind_pos h, mul_one, ← mul_add, add_tsub_cancel_of_le h]
    · rw [ind_neg fun c => h c.2, tsub_eq_zero_of_le (not_le.1 h).le]; simp
  · have := tsum_mass (gated middleDraw) (fun z => Stays S.σ ρ z.1) (keyView S named H A s mu) fun _ => 1
    simp only [one_mul, mul_one, mean_gated, mean_const] at this
    exact this.trans_le (ofReal_pr _ _).ge
  · have m0 := div_nonneg (le_max_right (1 - z * (∑ j ∈ range (n + 2), b ^ j) * stays S.σ ρ) 0) k0.le
    rw [T, ← ENNReal.ofReal_mul (zero_le_one.trans θ1), ← ENNReal.ofReal_mul' k0.le]
    refine (add_le_add (mul_le_mul_left l1 _) (tsub_le_iff_right.2 ?_)).trans ((ENNReal.ofReal_mul m0 ▸ (ENNReal.ofReal_add
      (mul_nonneg m0 (sub_nonneg.2 b1)) (le_max_right _ 0)).ge).trans (ENNReal.ofReal_le_ofReal (l2.trans_eq (by ring))))
    rw [← ENNReal.ofReal_one]
    exact le_trans (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.1 (le_max_left _ _))) ENNReal.ofReal_add_le

set_option exponentiation.threshold 900 in
omit F in
theorem caps_small : (0.6645 ^ 520 + 520 * (2 ^ 320)⁻¹ + 0.7622 ^ 800 : ℝ) ≤ 1 / 2 ^ 299 := by norm_num
theorem caps_le : excess (idealView H S ρ (n + 1) A s mu named)
    (law (simulated (fixedHash H) S ρ (n + 1) A (image A s) mu named (stockSigner H (n + 1) A s mu))) ≤ .ofReal (1 / 2 ^ 299) := by
  have cap {α : Type} {p : Plain (Option α)} {x : ℝ} (h : LowerBounds.Exact.pr p none ≤ x) (h1 : x < 1) (m : ℕ) :
      excess (given (law p) (· ≠ none)) (law (firstSome p m)) ≤ .ofReal (x ^ m) := by
    refine (excess_cap p (fun e => ?_) m).trans ?_
    · rw [LowerBounds.Exact.pr, e, ENNReal.toReal_one] at h; linarith
    · rw [ENNReal.ofReal_pow ((LowerBounds.Exact.pr_nonneg _ _).trans h)]
      exact pow_le_pow_left' ((ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal h)) _
  have a := (excess_triangle _ _ _).trans (add_le_add (cap (thinned_none H (image A s) mu n F.base) (by norm_num) 520)
    ((excess_first _ _ 520).trans (mul_le_mul_right (excess_thinned H (image A s) mu n F.base) _)))
  have b := cap (refusing_none H A s mu named F) (by norm_num) 800
  have c (o : Option Sig) : excess (o.elim ((·.getD (0, Outcome.refusedW)) <$> given (law (refusing (fixedHash H) S ρ (image A s) mu named)) (· ≠ none))
      fun σ => law (accepted (fixedHash H) S A (image A s) named σ)) (law (o.elim ((·.getD (0, Outcome.refusedW)) <$>
        firstSome (refusing (fixedHash H) S ρ (image A s) mu named) 800) (accepted (fixedHash H) S A (image A s) named))) ≤ .ofReal (0.7622 ^ 800) := by
    cases o
    · rw [Option.elim_none, Option.elim_none, law_map]; exact (excess_map ..).trans b
    · exact (excess_self _).trans_le zero_le
  rw [simulated, law_bind]
  refine (excess_bind_le_add _ _ fun z _ => ?_).trans ((add_le_add_left a (.ofReal (0.7622 ^ 800))).trans ?_)
  · dsimp only
    split_ifs
    · rw [law_bind]; exact (excess_bind_right ..).trans (mean_le _ fun o _ => c o)
    · exact (congrArg (excess · _) (PMF.pure_bind _ _)).trans_le (c none)
  · refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal caps_small)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, Nat.cast_ofNat]
omit F in
theorem oneMessage : OneMessage := fun H S ρ Λ δ' L A s mu named F typ hs hL => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hL
  exact ⟨under A _ named n F (passes_short hs).1 (passes_short hs).2 (typ s hs mu).1,
    (statDist_le_iff (by positivity)).2 (caps_le A _ named n F)⟩
end ExactSeeds.Filter.Proof
