import Common.Tools.Renyi
import LowerBounds.Reject.Gauss.Proof.Numbers
import LowerBounds.Nonce.Offset.Statement
/-! # The bound in closed form -/
noncomputable section
namespace LowerBounds.Nonce.Offset
open MeasureTheory ProbabilityTheory Real Set Function Common LowerBounds.Reject.Gauss
open scoped ENNReal NNReal
variable {T R n : ℕ} {D : Type}

theorem weight_cut {K c : ℝ} (hK : 0 < K) (hc : 0 ≤ c) :
    ∫⁻ y, weight K y * ENNReal.ofReal (exp (-(c * y) / 2)) ∂gaussianReal 0 1 ≤ ENNReal.ofReal (exp (-(c * K) / 2)) := by
  refine (lintegral_mono (g := fun y => weight K y * ENNReal.ofReal (exp (-(c * K) / 2))) fun y => ?_).trans ?_
  · by_cases hy : y ∈ Ioi K
    · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_left (le_of_lt hy) hc; linarith))) _
    · simp [Reject.Gauss.weight, indicator_of_notMem hy]
  · rw [lintegral_mul_const _ (measurable_weight K), weight_mean hK, one_mul]

/-- The step at one response: key parts that make `z` unlikely are weighed. -/
theorem one_point (M : Model T R n D) (j : Fin T) (d : D) (h : M.PiecesOk) {K η : ℝ} (hK : 0 < K) (hη : 0 < η)
    (z : Reject.Gauss.Vec R n) {F e : Reject.Gauss.Vec R n → ℝ≥0∞} (hF : Measurable F) (he : Measurable e) (G m : ℝ≥0∞)
    (h1 : ∀ u, F u ^ (1 / 2 : ℝ) ≤ G ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ))
    (h2 : ∀ u, G ^ (1 / 2 : ℝ) ≤ F u ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ))
    (hm : ∀ u, F u ≤ m * ENNReal.ofReal (M.pieceDensity j (z - M.mul d u))) :
    ∫⁻ u, F u ∂M.keyDist j ≤ ENNReal.ofReal (1 + η) * (ENNReal.ofReal (M.pieceDensity j z) *
        (m * ENNReal.ofReal (exp (-(√(form (M.chal d) (M.factor j) z) * K))))) +
      ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * ∫⁻ u, e u ∂M.keyDist j := by
  have hφ : 0 ≤ M.pieceDensity j z := M.pieceDensity_nonneg j z
  have shift : ∀ u, M.pieceDensity j (z - M.mul d u) ≤ M.pieceDensity j z * exp (∑ i, M.coef j d z i * u i) := fun u => by
    rw [← M.sum_coef]; exact density_shift (fun i => M.pieceVar j i.1) (fun i => M.pieceVar_ne j h i.1) z (M.mul d u)
  set q := form (M.chal d) (M.factor j) z with hqd
  rcases (form_nonneg (M.chal d) (M.factor_nonneg j) z).eq_or_lt with hq | hq
  · have hY : Measurable fun u : Reject.Gauss.Vec R n => ∑ i, M.coef j d z i * u i := by fun_prop
    have hmap : (M.keyDist j).map (fun u => ∑ i, M.coef j d z i * u i) = Measure.dirac 0 := by
      rw [Model.keyDist, map_linear, M.sum_coef_sq, ← hq, Real.toNNReal_zero, gaussianReal_zero_var]
    refine le_add_right ((lintegral_mono (g := fun u => m * ENNReal.ofReal (M.pieceDensity j z) *
      ENNReal.ofReal (exp (∑ i, M.coef j d z i * u i))) fun u => (hm u).trans ?_).trans ?_)
    · dsimp only; rw [mul_assoc, ← ENNReal.ofReal_mul hφ]; exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (shift u)) _
    · rw [lintegral_const_mul _ (by fun_prop), ← lintegral_map (f := fun y => ENNReal.ofReal (exp y)) (by fun_prop) hY,
        hmap, lintegral_dirac, hqd, ← hq]
      simp only [exp_zero, sqrt_zero, zero_mul, neg_zero, ENNReal.ofReal_one, mul_one]
      rw [mul_comm m]
      exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (le_add_of_nonneg_right hη.le))
  set χ := √q with hχd
  have hχ : 0 < χ := sqrt_pos.2 hq
  have hχ2 : χ ^ 2 = q := sq_sqrt hq.le
  let Y : Reject.Gauss.Vec R n → ℝ := fun u => ∑ i, (-M.coef j d z i / χ) * u i
  have hY : Measurable Y := by fun_prop
  have hmap : (M.keyDist j).map Y = gaussianReal 0 1 := by
    rw [Model.keyDist, map_linear]; congr 1
    have : ∑ i, (-M.coef j d z i / χ) ^ 2 * ((M.spread j i.1 ^ 2).toNNReal : ℝ) = q / χ ^ 2 := by
      rw [hqd, ← M.sum_coef_sq, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hχ2, div_self hq.ne', Real.toNNReal_one]
  have tr : ∀ {f : ℝ → ℝ≥0∞}, Measurable f → ∫⁻ u, f (Y u) ∂M.keyDist j = ∫⁻ y, f y ∂gaussianReal 0 1 :=
    fun hf => by rw [← hmap, lintegral_map hf hY]
  have hw := measurable_weight K
  have hr : 0 ≤ rarity K := by unfold rarity; positivity
  have hp := point (M.keyDist j) hF he (hw.comp hY) G (S := √(rarity K)) (sqrt_nonneg _) hη
    ((tr hw).trans (weight_mean hK))
    ((tr (f := fun y => weight K y ^ 2) (hw.pow_const 2)).trans_le (by rw [sq_sqrt hr]; exact weight_sq hK)) h1 h2
  refine hp.trans (add_le_add_left (mul_le_mul_right ?_ _) _)
  have hA : ∫⁻ u, (weight K ∘ Y) u * F u ^ (1 / 2 : ℝ) ∂M.keyDist j ≤
      (m * ENNReal.ofReal (M.pieceDensity j z)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (exp (-(χ * K) / 2)) := by
    have hf : Measurable fun y => weight K y * ENNReal.ofReal (exp (-(χ * y) / 2)) := hw.mul (by fun_prop)
    refine le_trans ?_ (mul_le_mul_right (weight_cut hK hχ.le) _)
    have hf' : Measurable fun u => weight K (Y u) * ENNReal.ofReal (exp (-(χ * Y u) / 2)) := hf.comp hY
    rw [← tr hf, ← lintegral_const_mul _ hf']
    refine lintegral_mono fun u => ?_
    have e1 : ∑ i, M.coef j d z i * u i = -(χ * Y u) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    have e3 : F u ^ (1 / 2 : ℝ) ≤ (m * ENNReal.ofReal (M.pieceDensity j z)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (exp (-(χ * Y u) / 2)) := by
      rw [show exp (-(χ * Y u) / 2) = exp (-(χ * Y u)) ^ (1 / 2 : ℝ) by rw [← exp_mul]; congr 1; ring,
        ← ENNReal.ofReal_rpow_of_pos (exp_pos _), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc,
        ← ENNReal.ofReal_mul hφ]
      exact ENNReal.rpow_le_rpow ((hm u).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (e1 ▸ shift u)) _)) (by norm_num)
    simp only [Function.comp]
    rw [mul_left_comm]; exact mul_le_mul_right e3 _
  refine (ENNReal.rpow_le_rpow hA (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_half_sq, ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul,
    show -(χ * K) / 2 * 2 = -(χ * K) by ring]
  ring

theorem exp_split {χ t ρ s q : ℝ} (ht : 0 ≤ t) (hχ : t ≤ χ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (h : t ≤ s * ρ) (hq : 0 ≤ q) :
    exp (-(√q * χ)) ≤ exp (-(t * ρ)) ∨ exp (-(√q * χ)) ≤ exp (-(t * ρ)) * (exp (s * ρ ^ 2) * exp (-(q * s))) := by
  have x0 := sqrt_nonneg q
  have x2 := sq_sqrt hq
  generalize √q = x at *
  have a := mul_le_mul_of_nonneg_left hχ x0
  rcases le_total ρ x with c | c
  · exact .inl (exp_le_exp.2 (by nlinarith))
  · rw [← exp_add, ← exp_add, ← x2]
    exact .inr (exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 h), mul_nonneg (mul_nonneg hs x0) (sub_nonneg.2 c)]))

variable (M : Model 1 R n D) (X : Offsets R n D)

theorem measurable_box : MeasurableSet {p : Reject.Gauss.Vec R n × Reject.Gauss.Vec R n | ∀ i, |p.2 i + p.1 i| < X.window i.1} := by
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const

theorem measurable_lands (d : D) [SFinite (X.dist d)] : Measurable (X.lands d) :=
  measurable_measure_prodMk_left (measurable_box X)

/-- The chance of one coefficient. -/
def inside (i : Fin R × Fin n) (a : ℝ) : ℝ≥0∞ := gaussianReal 0 (M.pieceVar 0 i.1) {y | |a + y| < X.window i.1}
theorem measurable_inside (i) : Measurable (inside M X i) :=
  measurable_measure_prodMk_left (s := {p : ℝ × ℝ | |p.1 + p.2| < X.window i.1}) (measurableSet_lt (by fun_prop) measurable_const)

theorem lands_mean (d : D) [SFinite (X.dist d)] :
    ∫⁻ z, X.lands d z ∂M.pieceDist 0 = ∫⁻ a, ∏ i, inside M X i (a i) ∂X.dist d := by
  refine (Measure.prod_apply (measurable_box X)).symm.trans ((Measure.prod_apply_symm (measurable_box X)).trans
    (lintegral_congr fun a => ?_))
  rw [show (fun z => (z, a)) ⁻¹' {p : Reject.Gauss.Vec R n × Reject.Gauss.Vec R n | ∀ i, |p.2 i + p.1 i| < X.window i.1} =
    univ.pi fun i => {y | |a i + y| < X.window i.1} by ext z; simp, Model.pieceDist, Measure.pi_pi]
  rfl

theorem window_le {K : ℝ≥0∞} (hS : X.Spread M K) {m : ℕ} (hm : 1 ≤ m) :
    mean M.data (fun d => ∫⁻ z, X.lands d z ∂M.pieceDist 0) ≤ (K * ∏ r, X.share M r m ^ n) ^ (1 / m : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := hS
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have m1 : (1 / m : ℝ) ≤ 1 := (div_le_one m0).2 (by exact_mod_cast hm)
  have hg : Measurable fun a : Reject.Gauss.Vec R n => ∏ i, inside M X i (a i) ^ m :=
    Finset.measurable_prod _ fun i _ => ((measurable_inside M X i).comp (measurable_pi_apply i)).pow_const m
  refine (mean_mono _ (g' := fun d => (∫⁻ a, ∏ i, inside M X i (a i) ^ m ∂X.dist d) ^ (1 / m : ℝ)) fun d _ => ?_).trans
    ((mean_rpow_le _ _ (by positivity) m1).trans (ENNReal.rpow_le_rpow ((h3 _ hg).trans_eq ?_) (by positivity)))
  · have jen := ENNReal.lintegral_mul_norm_pow_le (μ := X.dist d) hg.aemeasurable (g := fun _ => 1) aemeasurable_const
      (p := 1 / m) (q := 1 - 1 / m) (by positivity) (by linarith) (by ring)
    simp only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at jen
    rw [lands_mean]
    refine le_trans (lintegral_mono fun a => le_of_eq ?_) jen
    rw [Finset.prod_pow, one_div, ENNReal.pow_rpow_inv_natCast (by omega)]
  · rw [lintegral_pi_prod (fun i : Fin R × Fin n => X.base i.1) fun i => (measurable_inside M X i).pow_const m,
      Fintype.prod_prod_type]
    simp [Offsets.share, inside]

theorem tail_le (h : M.PiecesOk) {τ s : ℝ} (hτ : 0 < τ) (hc : M.ChallengesOk τ) (hs : 0 ≤ s) (d : D) :
    ∫⁻ z, ENNReal.ofReal (exp (-(form (M.chal d) (M.factor 0) z * s))) ∂M.pieceDist 0 ≤
      ENNReal.ofReal (∏ r, (1 + 2 * (M.spread 0 r ^ 2 / M.pieceVar 0 r) * τ ^ 2 * s) ^ (-(n / (2 * τ)) : ℝ)) := by
  have hm := measurable_form (M.chal d) (M.factor 0)
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (form_nonneg _ (M.factor_nonneg 0) z) hs))))
    (ae_of_all _ fun z => (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ((laplace_form (M.chal d) (fun r => M.pieceVar 0 r) (M.factor_nonneg 0) hτ hs (hc d).1
    (hc d).2).trans_eq (Finset.prod_congr rfl fun r _ => ?_))
  have : (M.pieceVar 0 r : ℝ) ≠ 0 := by exact_mod_cast M.pieceVar_ne 0 h r
  congr 4
  unfold Model.factor; field_simp

theorem offsetBound : OffsetBound := fun R n D M X K τ ε χ t ρ s m ht h hτ hc hI hS hε hk hχ hg t0 t1 ρ0 s0 ts hm => by
  obtain ⟨G, hG, herr⟩ := hk 0
  have hB : ∀ i, M.Allowed i honest := M.allowed_honest
  have x0 : 0 < gain ε χ := by unfold gain; positivity
  set x := gain ε χ with hx
  have x1 : 0 < 1 - x := sub_pos.2 hg
  have hη : 0 < x / (1 - x) := div_pos x0 x1
  set tail := ∏ r, (1 + 2 * (M.spread 0 r ^ 2 / M.pieceVar 0 r) * τ ^ 2 * s) ^ (-(n / (2 * τ)) : ℝ)
  have at_d : ∀ d, ∫⁻ y, ENNReal.ofReal (M.acc d y) ∂M.playDist (fun _ => honest) d ≤
      ENNReal.ofReal (1 + x / (1 - x)) * (ENNReal.ofReal (exp (-(t * ρ))) *
        (∫⁻ z, X.lands d z ∂M.pieceDist 0 + ENNReal.ofReal (exp (s * ρ ^ 2) * tail))) +
      ENNReal.ofReal ((1 + 1 / (x / (1 - x))) * (1 + √(rarity χ)) ^ 2) *
        ∫⁻ y, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (M.passDensity 0 d y u z) (G d (y, z)))
          ∂volume ∂M.keyDist 0 ∂M.playDist (fun _ => honest) d := fun d => by
    have := Model.prob_play d hB
    have := hS.1 d
    have hPx := Model.measurable_passDensity_left (M := M) 0 d ht
    have hGx : ∀ z, Measurable fun y => G d (y, z) := fun z => (hG d).comp measurable_prodMk_right
    have hE := Model.measurable_error (M := M) 0 d ht (hG d)
    have hF := Model.measurable_section (M.playDist (fun _ => honest) d)
      (h := fun y u z => ENNReal.ofReal (M.passDensity 0 d y u z)) (Model.measurable_passDensity 0 d ht).ennreal_ofReal
    have he := Model.measurable_section (M.playDist (fun _ => honest) d)
      (h := fun y u z => ENNReal.ofReal (hell (M.passDensity 0 d y u z) (G d (y, z)))) hE
    have hq := measurable_form (M.chal d) (M.factor 0)
    have hl := measurable_lands X d
    have hf : Measurable fun z => X.lands d z * ENNReal.ofReal (exp (-(√(form (M.chal d) (M.factor 0) z) * χ))) :=
      hl.mul (by fun_prop)
    have hd : Measurable fun z => ENNReal.ofReal (M.pieceDensity 0 z) *
        (X.lands d z * ENNReal.ofReal (exp (-(√(form (M.chal d) (M.factor 0) z) * χ)))) :=
      (M.measurable_pieceDensity 0).ennreal_ofReal.mul hf
    rw [Model.pass_eq 0 d ht h hB rfl, swap_three (M.playDist (fun _ => honest) d) (M.keyDist 0) volume
      (h := fun y u z => ENNReal.ofReal (hell (M.passDensity 0 d y u z) (G d (y, z)))) hE]
    refine (lintegral_mono fun z => one_point M 0 d h hχ hη z (hF z) (he z)
      (∫⁻ y, ENNReal.ofReal (G d (y, z)) ∂M.playDist (fun _ => honest) d) (X.lands d z)
      (fun u => sqrt_mix _ (hPx u z) (hGx z)) (fun u => ?_) fun u => ?_).trans ?_
    · simp_rw [hell_comm _ (G d _)]
      exact sqrt_mix _ (hGx z) (hPx u z)
    · rw [Model.mean_passDensity, mul_comm]
      refine mul_le_mul_left ((lintegral_mono fun y => hI d _).trans_eq ?_) _
      simp
    rw [lintegral_add_left (hd.const_mul _), lintegral_const_mul _ hd, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← M.lintegral_pieceDist 0 h hf]
    refine add_le_add_left (mul_le_mul_right ?_ _) _
    refine (lintegral_mono (g := fun z => ENNReal.ofReal (exp (-(t * ρ))) * (X.lands d z + ENNReal.ofReal (exp (s * ρ ^ 2)) *
      ENNReal.ofReal (exp (-(form (M.chal d) (M.factor 0) z * s))))) fun z => ?_).trans ?_
    · rcases exp_split t0 t1 ρ0 s0 ts (form_nonneg (M.chal d) (M.factor_nonneg 0) z) with c | c
      · rw [mul_comm]; exact mul_le_mul' (ENNReal.ofReal_le_ofReal c) le_self_add
      · refine (mul_le_of_le_one_left' prob_le_one).trans ((ENNReal.ofReal_le_ofReal c).trans ?_)
        rw [ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_mul (exp_pos _).le]
        exact mul_le_mul_right le_add_self _
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hl,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (exp_pos _).le]
      exact mul_le_mul_right (add_le_add_right (mul_le_mul_right (tail_le M h hτ hc s0 d) _) _) _
  have all := (mean_mono M.data fun d _ => at_d d).trans_eq (mean_add ..)
  rw [mean_mul, mean_mul, mean_mul, mean_add_const] at all
  replace all : M.passHonest ≤ _ := all.trans (add_le_add (mul_le_mul_right (mul_le_mul_right
    (add_le_add_left (window_le M X hS hm) _) _) _) (mul_le_mul_right herr _))
  have p1 : M.passHonest ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (Model.pass_le_one ht hB)
  generalize (K * ∏ r, X.share M r m ^ n) ^ (1 / m : ℝ) + ENNReal.ofReal (exp (s * ρ ^ 2) * tail) = A at all ⊢
  generalize M.passHonest = p at all p1 ⊢
  have e : (1 + 1 / (x / (1 - x))) * (1 + √(rarity χ)) ^ 2 * ε = x := by
    have : (1 + √(rarity χ)) ^ 2 * ε = x ^ 2 := by rw [hx, gain, mul_pow, sq_sqrt hε.le, mul_comm]
    rw [mul_assoc, this]; field_simp; ring
  rw [← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal ε), ← ENNReal.ofReal_mul (by positivity), e] at all
  have k : ENNReal.ofReal (1 - x) * p ≤ ENNReal.ofReal (1 + x / (1 - x)) * (ENNReal.ofReal (exp (-(t * ρ))) * A) := by
    refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal x * p) (by finiteness)).1 (le_trans (le_of_eq ?_) all)
    rw [← add_mul, ← ENNReal.ofReal_add x1.le x0.le, sub_add_cancel, ENNReal.ofReal_one, one_mul]
  calc p = ENNReal.ofReal (1 - x)⁻¹ * (ENNReal.ofReal (1 - x) * p) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ x1.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul_right k _
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp; ring

end LowerBounds.Nonce.Offset
