import LowerBounds.Reject.Gauss.Proof.Local
/-! # The bound for one party, linear in its chance of sending a transcript

At a response `z` the weight `W` picks the key parts that make `z` unlikely. By Cauchy and Schwarz, the square of the mean
of `W √F` is at most the mean of `W e^(-χ Y / 2)` times the mean of `W e^(χ Y / 2) F`, which is linear in `F`. So the bound
for one party is an integral against one measure on its states, and the mass of this measure is at most `kept`. -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Set
open LowerBounds.Reject.Gauss
open scoped ENNReal NNReal

variable {T R n : ℕ} {E : Type} (M : Model T R n E) (j : Fin T) (d : E)

/-- The deviation over key parts of the log density at the response `z`. -/
def dev (z : Vec R n) : ℝ := √(form (M.chal d) (M.factor j) z)

/-- How unlikely the key part `u` makes the response `z`, in deviations. -/
def score (z u : Vec R n) : ℝ := ∑ i, (-M.coef j d z i / dev M j d z) * u i

/-- The bound on the mean of `W e^(-χ Y / 2)`. -/
def cap (K κ : ℝ) (z : Vec R n) : ℝ≥0∞ := ENNReal.ofReal (exp (-κ / 2) * (κ / (dev M j d z * level K)) ^ (κ / 2))

/-- The density of the measure, at the response `z` and the key part `u`. -/
def tilt (K κ : ℝ) (z u : Vec R n) : ℝ≥0∞ :=
  cap M j d K κ z * (weight K (score M j d z u) * ENNReal.ofReal (exp (dev M j d z * score M j d z u / 2)))

theorem measurable_dev : Measurable (dev M j d) := (measurable_form _ _).sqrt

theorem measurable_score : Measurable fun p : Vec R n × Vec R n => score M j d p.1 p.2 := by
  have h : Measurable fun p : Vec R n × Vec R n => dev M j d p.1 := (measurable_dev M j d).comp measurable_fst
  refine Finset.measurable_sum _ fun i _ => (Measurable.div ?_ h).mul (by fun_prop)
  unfold Model.coef; fun_prop

theorem measurable_tilt (K κ : ℝ) : Measurable fun p : Vec R n × Vec R n => tilt M j d K κ p.1 p.2 := by
  have h : Measurable fun p : Vec R n × Vec R n => dev M j d p.1 := (measurable_dev M j d).comp measurable_fst
  have hs := measurable_score M j d
  exact ((((measurable_const.div (h.mul_const _)).pow_const _).const_mul _).ennreal_ofReal).mul
    (((measurable_weight K).comp hs).mul ((h.mul hs).div_const _).exp.ennreal_ofReal)

variable {M j d}

theorem lintegral_score {z : Vec R n} (hq : 0 < form (M.chal d) (M.factor j) z) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f (score M j d z u) ∂M.keyDist j = ∫⁻ y, f y ∂gaussianReal 0 1 := by
  have hY : Measurable (score M j d z) := by unfold score; fun_prop
  have hmap : (M.keyDist j).map (score M j d z) = gaussianReal 0 1 := by
    unfold score
    rw [Model.keyDist, map_linear]; congr 1
    have : ∑ i, (-M.coef j d z i / dev M j d z) ^ 2 * ((M.spread j i.1 ^ 2).toNNReal : ℝ) =
        form (M.chal d) (M.factor j) z / dev M j d z ^ 2 := by
      rw [← Model.sum_coef_sq, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, dev, sq_sqrt hq.le, div_self hq.ne', Real.toNNReal_one]
  rw [← hmap, lintegral_map hf hY]

theorem weight_exp_le {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) {z : Vec R n}
    (hq : 0 < form (M.chal d) (M.factor j) z) :
    ∫⁻ u, weight K (score M j d z u) * ENNReal.ofReal (exp (-(dev M j d z * score M j d z u) / 2)) ∂M.keyDist j ≤
      cap M j d K κ z :=
  (lintegral_score hq (f := fun y => weight K y * ENNReal.ofReal (exp (-(dev M j d z * y) / 2)))
    ((measurable_weight K).mul (by fun_prop))).trans_le (weight_exp hK (sqrt_pos.2 hq) hκ hκ2)

/-- Cauchy and Schwarz at one response. -/
theorem weighted_sq_le {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) {z : Vec R n}
    (hq : 0 < form (M.chal d) (M.factor j) z) {F : Vec R n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, weight K (score M j d z u) * F u ^ (1 / 2 : ℝ) ∂M.keyDist j) ^ (2 : ℝ) ≤
      ∫⁻ u, tilt M j d K κ z u * F u ∂M.keyDist j := by
  have hY : Measurable (score M j d z) := by unfold score; fun_prop
  have hw := (measurable_weight K).comp hY
  let a : Vec R n → ℝ≥0∞ := fun u =>
    weight K (score M j d z u) * ENNReal.ofReal (exp (-(dev M j d z * score M j d z u) / 2))
  let b : Vec R n → ℝ≥0∞ := fun u =>
    weight K (score M j d z u) * ENNReal.ofReal (exp (dev M j d z * score M j d z u / 2)) * F u
  have ha : Measurable a := hw.mul (by fun_prop)
  have hb : Measurable b := (hw.mul (by fun_prop)).mul hF
  have hold := ENNReal.lintegral_mul_le_Lp_mul_Lq (M.keyDist j) (p := 2) (q := 2) Real.HolderConjugate.two_two
    (f := fun u => a u ^ (1 / 2 : ℝ)) (g := fun u => b u ^ (1 / 2 : ℝ)) (by fun_prop) (by fun_prop)
  simp only [Pi.mul_apply, rpow_half_sq] at hold
  have e : ∀ u, weight K (score M j d z u) * F u ^ (1 / 2 : ℝ) = a u ^ (1 / 2 : ℝ) * b u ^ (1 / 2 : ℝ) := fun u => by
    have e1 : ENNReal.ofReal (exp (-(dev M j d z * score M j d z u) / 2)) *
        ENNReal.ofReal (exp (dev M j d z * score M j d z u / 2)) = 1 := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_div, neg_add_cancel, exp_zero, ENNReal.ofReal_one]
    have e2 : a u * b u = weight K (score M j d z u) ^ (2 : ℝ) * F u := by
      rw [ENNReal.rpow_two, ← mul_one (_ * F u), ← e1]; ring
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul]
    norm_num
  simp_rw [e]
  refine (ENNReal.rpow_le_rpow hold (by norm_num)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_half_sq, rpow_half_sq]
  refine (mul_le_mul_left (weight_exp_le hK hκ hκ2 hq) _).trans (le_of_eq ?_)
  rw [← lintegral_const_mul _ hb]
  exact lintegral_congr fun u => by simp only [tilt, b, mul_assoc]

/-- The mass of the measure at one response. -/
theorem tilt_mass (h : M.PiecesOk) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) {z : Vec R n}
    (hq : 0 < form (M.chal d) (M.factor j) z) :
    ∫⁻ u, ENNReal.ofReal (M.pieceDensity j (z - M.mul d u)) * tilt M j d K κ z u ∂M.keyDist j ≤
      ENNReal.ofReal (exp (-κ) * (κ / level K) ^ κ) *
        (ENNReal.ofReal (M.pieceDensity j z) * (ENNReal.ofReal (form (M.chal d) (M.factor j) z))⁻¹ ^ (κ / 2)) := by
  have hL := level_pos hK
  have hχ : 0 < dev M j d z := sqrt_pos.2 hq
  have hχ2 : dev M j d z ^ 2 = form (M.chal d) (M.factor j) z := sq_sqrt hq.le
  have hφ := M.pieceDensity_nonneg j z
  have hY : Measurable (score M j d z) := by unfold score; fun_prop
  have ha : Measurable fun u =>
      weight K (score M j d z u) * ENNReal.ofReal (exp (-(dev M j d z * score M j d z u) / 2)) :=
    ((measurable_weight K).comp hY).mul (by fun_prop)
  calc _ ≤ ∫⁻ u, ENNReal.ofReal (M.pieceDensity j z) * cap M j d K κ z * (weight K (score M j d z u) *
          ENNReal.ofReal (exp (-(dev M j d z * score M j d z u) / 2))) ∂M.keyDist j := by
        refine lintegral_mono fun u => ?_
        have e1 : ∑ i, z i * M.mul d u i / M.pieceVar j i.1 = -(dev M j d z * score M j d z u) := by
          rw [Model.sum_coef, score, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by field_simp
        have e2 : M.pieceDensity j (z - M.mul d u) ≤ M.pieceDensity j z * exp (-(dev M j d z * score M j d z u)) := by
          rw [← e1]; exact density_shift (fun i => M.pieceVar j i.1) (fun i => M.pieceVar_ne j h i.1) z (M.mul d u)
        have e3 : ENNReal.ofReal (exp (-(dev M j d z * score M j d z u) / 2)) =
            ENNReal.ofReal (exp (-(dev M j d z * score M j d z u))) *
              ENNReal.ofReal (exp (dev M j d z * score M j d z u / 2)) := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
        refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal e2) _).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul hφ, e3, tilt]; ring
    _ ≤ ENNReal.ofReal (M.pieceDensity j z) * cap M j d K κ z * cap M j d K κ z := by
        rw [lintegral_const_mul _ ha]; exact mul_le_mul_right (weight_exp_le hK hκ hκ2 hq) _
    _ = _ := by
        have e4 : (exp (-κ / 2) * (κ / (dev M j d z * level K)) ^ (κ / 2)) ^ (2 : ℝ) =
            exp (-κ) * (κ / level K) ^ κ * (form (M.chal d) (M.factor j) z)⁻¹ ^ (κ / 2) := by
          rw [mul_rpow (by positivity) (by positivity), ← exp_mul, ← rpow_mul (by positivity),
            show κ / (dev M j d z * level K) = κ / level K * (dev M j d z)⁻¹ by field_simp,
            mul_rpow (by positivity) (by positivity), ← hχ2, ← inv_pow, ← rpow_natCast, ← rpow_mul (by positivity),
            mul_assoc]
          congr 2 <;> congr 1 <;> push_cast <;> ring
        rw [mul_assoc, ← sq, ← ENNReal.rpow_two, cap, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), e4,
          ← ENNReal.ofReal_inv_of_pos hq, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        ring

variable (M j d)

/-- The measure on party `j`'s states. -/
def tilted (K κ : ℝ) : Measure (State R n) :=
  (M.stateDist j).withDensity fun s => tilt M j d K κ (s.2 + M.mul d s.1) s.1

theorem lintegral_tilted (h : M.PiecesOk) (K κ : ℝ) {m : State R n → ℝ≥0∞} (hm : Measurable m) :
    ∫⁻ s, m s ∂tilted M j d K κ = ∫⁻ z, ∫⁻ u, ENNReal.ofReal (M.pieceDensity j (z - M.mul d u)) *
      (tilt M j d K κ z u * m (u, z - M.mul d u)) ∂M.keyDist j := by
  have hfw : Measurable fun s : State R n => (s.2 + M.mul d s.1, s.1) :=
    (measurable_snd.add ((M.measurable_mul d).comp measurable_fst)).prodMk measurable_fst
  have h0 := (measurable_tilt M j d K κ).comp hfw
  have hden : Measurable fun s : State R n => tilt M j d K κ (s.2 + M.mul d s.1) s.1 := h0
  rw [tilted, lintegral_withDensity_eq_lintegral_mul _ hden hm, M.lintegral_stateDist j d h (hden.mul hm)]
  simp only [Pi.mul_apply, sub_add_cancel]

theorem form_pos (h : M.PiecesOk)
    (inv : ∫⁻ z, (ENNReal.ofReal (form (M.chal d) (M.factor j) z))⁻¹ ∂M.pieceDist j ≠ ∞) :
    ∀ᵐ z, 0 < form (M.chal d) (M.factor j) z := by
  have hq : Measurable fun z => (ENNReal.ofReal (form (M.chal d) (M.factor j) z))⁻¹ :=
    (measurable_form _ _).ennreal_ofReal.inv
  have h1 : ∀ᵐ z ∂M.pieceDist j, 0 < form (M.chal d) (M.factor j) z :=
    (ae_lt_top hq inv).mono fun z hz => ENNReal.ofReal_pos.1 (ENNReal.inv_lt_top.1 hz)
  rw [Model.pieceDist, pi_density (fun rk : Fin R × Fin n => M.pieceVar j rk.1) fun i => M.pieceVar_ne j h i.1] at h1
  exact withDensity_absolutelyContinuous' (M.measurable_pieceDensity j).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun z => (ENNReal.ofReal_pos.2
      (Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (M.pieceVar_ne j h i.1))).ne') h1

theorem tilted_mass (h : M.PiecesOk) {τ K κ : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ) (hw : Weights n τ w) (hK : 0 < K)
    (hκ : 0 < κ) (hκ2 : κ ≤ 2)
    (inv : ∫⁻ z, (ENNReal.ofReal (form (M.chal d) (M.factor j) z))⁻¹ ∂M.pieceDist j ≤ ENNReal.ofReal (M.inverse j τ w)) :
    tilted M j d K κ univ ≤ ENNReal.ofReal (M.kept j τ K κ w) := by
  have hL := level_pos hK
  have hq : Measurable fun z => (ENNReal.ofReal (form (M.chal d) (M.factor j) z))⁻¹ :=
    (measurable_form _ _).ennreal_ofReal.inv
  have hd : Measurable fun z => ENNReal.ofReal (M.pieceDensity j z) *
      (ENNReal.ofReal (form (M.chal d) (M.factor j) z))⁻¹ ^ (κ / 2) :=
    (M.measurable_pieceDensity j).ennreal_ofReal.mul (hq.pow_const _)
  have hpos := form_pos M j d h (inv.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← lintegral_one, lintegral_tilted M j d h K κ measurable_const]
  simp only [mul_one]
  refine (lintegral_mono_ae (hpos.mono fun z hz => tilt_mass h hK hκ hκ2 hz)).trans ?_
  rw [lintegral_const_mul _ hd, ← M.lintegral_pieceDist j h (hq.pow_const _)]
  have jen := ENNReal.lintegral_mul_norm_pow_le (μ := M.pieceDist j) hq.aemeasurable
    (g := fun _ => 1) aemeasurable_const (p := κ / 2) (q := 1 - κ / 2) (by positivity) (by linarith) (by ring)
  simp only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at jen
  have hi := M.inverse_nonneg j hτ hw
  refine (mul_le_mul_right (jen.trans (ENNReal.rpow_le_rpow inv (by positivity))) _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg hi (by positivity), ← ENNReal.ofReal_mul (by positivity), Model.kept]

/-- The linear bound at one response. -/
theorem point_linear {K κ η : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η) {z : Vec R n}
    (hz : 0 < form (M.chal d) (M.factor j) z) {F e : Vec R n → ℝ≥0∞} (hF : Measurable F) (he : Measurable e)
    (G : ℝ≥0∞) (h1 : ∀ u, F u ^ (1 / 2 : ℝ) ≤ G ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ))
    (h2 : ∀ u, G ^ (1 / 2 : ℝ) ≤ F u ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ)) :
    ∫⁻ u, F u ∂M.keyDist j ≤ ENNReal.ofReal (1 + η) * ∫⁻ u, tilt M j d K κ z u * F u ∂M.keyDist j +
      ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * ∫⁻ u, e u ∂M.keyDist j := by
  have hr : 0 ≤ rarity K := by unfold rarity; positivity
  have hY : Measurable (score M j d z) := by unfold score; fun_prop
  have hW : Measurable fun u => weight K (score M j d z u) := (measurable_weight K).comp hY
  exact (point (M.keyDist j) hF he hW G (S := √(rarity K))
    (sqrt_nonneg _) hη ((lintegral_score hz (measurable_weight K)).trans (weight_mean hK))
    ((lintegral_score hz (f := fun y => weight K y ^ 2) ((measurable_weight K).pow_const 2)).trans_le
      (by rw [sq_sqrt hr]; exact weight_sq hK)) h1 h2).trans
    (add_le_add_left (mul_le_mul_right (weighted_sq_le hK hκ hκ2 hz hF) _) _)

/-- A measure on party `j`'s states, of mass at most `kept`, against which the bound for one party is linear. -/
theorem exists_measure (h : M.PiecesOk) {τ K κ : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ)
    (hc1 : n * τ ≤ ∑ a, ∑ b, M.chal d a b ^ 2)
    (hc2 : ∀ v : Fin n → ℝ, ∑ b, (∑ a, M.chal d a b * v a) ^ 2 ≤ τ ^ 2 * ∑ a, v a ^ 2)
    (hw : Weights n τ w) (hs : ∀ r, 0 < w r → M.spread j r ≠ 0) (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) :
    ∃ ν : Measure (State R n), ν univ ≤ ENNReal.ofReal (M.kept j τ K κ w) ∧
      ∀ {η : ℝ}, 0 < η → ∀ {m : State R n → ℝ≥0∞}, Measurable m → ∀ (c : ℝ≥0∞) (G : Vec R n → ℝ≥0∞)
        {e : Vec R n → Vec R n → ℝ≥0∞}, (∀ z, Measurable (e z)) →
        (∀ z u, (c * (ENNReal.ofReal (M.pieceDensity j (z - M.mul d u)) * m (u, z - M.mul d u))) ^ (1 / 2 : ℝ) ≤
          G z ^ (1 / 2 : ℝ) + e z u ^ (1 / 2 : ℝ)) →
        (∀ z u, G z ^ (1 / 2 : ℝ) ≤
          (c * (ENNReal.ofReal (M.pieceDensity j (z - M.mul d u)) * m (u, z - M.mul d u))) ^ (1 / 2 : ℝ) +
            e z u ^ (1 / 2 : ℝ)) →
        c * ∫⁻ s, m s ∂M.stateDist j ≤ ENNReal.ofReal (1 + η) * (c * ∫⁻ s, m s ∂ν) +
          ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * ∫⁻ z, ∫⁻ u, e z u ∂M.keyDist j := by
  have inv : ∫⁻ z, (ENNReal.ofReal (form (M.chal d) (M.factor j) z))⁻¹ ∂M.pieceDist j ≤
      ENNReal.ofReal (M.inverse j τ w) :=
    inverse_form (M.chal d) (fun r => M.pieceVar j r) (M.factor_nonneg j) hτ hc1 hc2 hw fun r hr => by
      have h0 : (0 : ℝ) < M.pieceVar j r := by exact_mod_cast pos_iff_ne_zero.2 (M.pieceVar_ne j h r)
      have := sq_pos_of_ne_zero (hs r hr)
      unfold Model.factor; positivity
  refine ⟨tilted M j d K κ, tilted_mass M j d h hτ hw hK hκ hκ2 inv, fun {η} hη {m} hm c G e he h1 h2 => ?_⟩
  have hpos := form_pos M j d h (inv.trans_lt ENNReal.ofReal_lt_top).ne
  have hb := M.measurable_back d
  have h3 := ((M.measurable_pieceDensity j).comp hb.snd).ennreal_ofReal
  have h4 := hm.comp hb
  let F : Vec R n × Vec R n → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (M.pieceDensity j (p.1 - M.mul d p.2)) * m (p.2, p.1 - M.mul d p.2)
  let A : Vec R n × Vec R n → ℝ≥0∞ := fun p => ENNReal.ofReal (M.pieceDensity j (p.1 - M.mul d p.2)) *
    (tilt M j d K κ p.1 p.2 * m (p.2, p.1 - M.mul d p.2))
  have hF : Measurable F := h3.mul h4
  have hA : Measurable A := h3.mul ((measurable_tilt M j d K κ).mul h4)
  have hF' : Measurable fun z => ∫⁻ u, F (z, u) ∂M.keyDist j := hF.lintegral_prod_right'
  have hA' : Measurable fun z => ∫⁻ u, A (z, u) ∂M.keyDist j := hA.lintegral_prod_right'
  calc c * ∫⁻ s, m s ∂M.stateDist j = ∫⁻ z, c * ∫⁻ u, F (z, u) ∂M.keyDist j := by
        rw [M.lintegral_stateDist j d h hm, lintegral_const_mul _ hF']
    _ ≤ ∫⁻ z, (ENNReal.ofReal (1 + η) * (c * ∫⁻ u, A (z, u) ∂M.keyDist j) +
          ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * ∫⁻ u, e z u ∂M.keyDist j) := by
        refine lintegral_mono_ae (hpos.mono fun z hz => ?_)
        have hFz : Measurable fun u => F (z, u) := hF.comp measurable_prodMk_left
        have hAz : Measurable fun u => A (z, u) := hA.comp measurable_prodMk_left
        rw [← lintegral_const_mul c hFz, ← lintegral_const_mul c hAz]
        refine (point_linear M j d hK hκ hκ2 hη hz (hFz.const_mul c) (he z) (G z) (h1 z) (h2 z)).trans (le_of_eq ?_)
        congr 2
        exact lintegral_congr fun u => by simp only [F, A]; ring
    _ = _ := by
        rw [lintegral_add_left ((hA'.const_mul c).const_mul _), lintegral_const_mul _ (hA'.const_mul c),
          lintegral_const_mul _ hA', lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tilted M j d h K κ hm]

end LowerBounds.Reject.Talk
