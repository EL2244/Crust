import LowerBounds.Reject.Gauss.Witness.Mldsa
/-! # A joint cut inside one block, and local cuts outside it -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset Common
open LowerBounds.Reject.Gauss
open scoped ENNReal

/-- A function of the entries in `S` and a function of the other entries are independent under a product. -/
theorem lintegral_two {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (S : Finset ι) {f h : (ι → X) → ℝ≥0∞} (hf : Measurable f) (hh : Measurable h)
    (df : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) (dh : ∀ x y, (∀ i ∉ S, x i = y i) → h x = h y) :
    ∫⁻ x, f x * h x ∂Measure.pi μ = (∫⁻ x, f x ∂Measure.pi μ) * ∫⁻ x, h x ∂Measure.pi μ := by
  have hm : Measurable fun p : (ι → X) × (ι → X) => S.piecewise p.1 p.2 := Measurable.of_eval fun i => by
    by_cases hi : i ∈ S
    · simp only [piecewise_eq_of_mem _ _ _ hi]; fun_prop
    · simp only [piecewise_eq_of_notMem _ _ _ hi]; fun_prop
  have e : ((Measure.pi μ).prod (Measure.pi μ)).map (fun p => S.piecewise p.1 p.2) = Measure.pi μ := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    have h1 : (fun p : (ι → X) × (ι → X) => S.piecewise p.1 p.2) ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun i => if i ∈ S then s i else Set.univ) ×ˢ
          (Set.univ.pi fun i => if i ∈ S then Set.univ else s i) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod, ← forall_and]
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ S <;> simp [hi]
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), h1, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
      ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi]
  have hfh : Measurable fun x => f x * h x := hf.mul hh
  conv_lhs => rw [← e, lintegral_map hfh hm]
  rw [← lintegral_prod_mul hf.aemeasurable hh.aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [df _ p.1 fun i hi => piecewise_eq_of_mem _ _ _ hi, dh _ p.2 fun i hi => piecewise_eq_of_notMem _ _ _ hi]

variable {T R n : ℕ} {D : Type} {M : Model T R n D}

/-- **The block cut.** The parties in `S` run the joint cut at level `g₀`, and each other party cuts alone at level `g`.
It is key-free in honest play, and it passes often. -/
theorem blockCut (h : M.PiecesOk) (S : Finset (Fin T)) {g₀ μ₀ g μ ε : ℝ} {s₀ s : ℕ} (hg₀ : 0 ≤ g₀) (hs₀ : 0 < s₀)
    (hμ₀ : 0 ≤ μ₀) (hg : 0 ≤ g) (hs : 0 < s) (hμ0 : 0 ≤ μ) (hε : 0 ≤ ε) (ht : M.TestOk)
    (hl : ∀ d x, M.acc d x = min 1 (g₀ * ∏ i ∈ S, M.ratio i d (x i)) * ∏ i ∈ Sᶜ, min 1 (g * M.ratio i d (x i)))
    (hm₀ : ∀ j d, ∫⁻ x, ENNReal.ofReal (M.ratio j d x ^ (s₀ + 1)) ∂M.stateDist j ≤ ENNReal.ofReal μ₀)
    (hm : ∀ j d, ∫⁻ x, ENNReal.ofReal (M.ratio j d x ^ (s + 1)) ∂M.stateDist j ≤ ENNReal.ofReal μ)
    (he₀ : g₀ ^ (s₀ + 1) * μ₀ ^ #S / (exp 1 * s₀) ^ 2 ≤ ε * (g₀ - g₀ ^ (s₀ + 1) * μ₀ ^ #S))
    (he : g ^ (s + 1) * μ / (exp 1 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ)) :
    M.KeyFreeChecked ε ∧
      ENNReal.ofReal (g₀ - g₀ ^ (s₀ + 1) * μ₀ ^ #S) * ENNReal.ofReal (g - g ^ (s + 1) * μ) ^ #Sᶜ ≤ M.passHonest := by
  have hr := M.measurable_ratio
  have r0 := M.ratio_nonneg
  have l0 : ∀ j d a, 0 ≤ min 1 (g * M.ratio j d a) := fun j d a => le_min zero_le_one (mul_nonneg hg (r0 j d a))
  have lm : ∀ j d, Measurable fun a => min 1 (g * M.ratio j d a) := fun j d =>
    measurable_const.min ((hr j d).const_mul g)
  have pp : ∀ (A : Finset (Fin T)) {f : Fin T → State R n → ℝ≥0∞}, (∀ i, Measurable (f i)) →
      ∫⁻ x, ∏ i ∈ A, f i (x i) ∂Measure.pi M.stateDist = ∏ i ∈ A, ∫⁻ a, f i a ∂M.stateDist i := fun A f hf => by
    have e := lintegral_pi_prod M.stateDist (f := fun i a => if i ∈ A then f i a else 1)
      fun i => by split_ifs; exacts [hf i, measurable_const]
    simp only [Fintype.prod_ite_mem] at e
    rw [e, ← Fintype.prod_ite_mem A]
    exact prod_congr rfl fun i _ => by split_ifs <;> simp
  let p : D → (Fin T → State R n) → ℝ := fun d x => ∏ i ∈ S, M.ratio i d (x i)
  let b : D → (Fin T → State R n) → ℝ := fun d x => ∏ i ∈ Sᶜ, min 1 (g * M.ratio i d (x i))
  have pm : ∀ d, Measurable (p d) := fun d => Finset.measurable_prod _ fun j _ => (hr j d).comp (measurable_pi_apply j)
  have bm : ∀ d, Measurable (b d) := fun d => Finset.measurable_prod _ fun j _ => (lm j d).comp (measurable_pi_apply j)
  have p0 : ∀ d x, 0 ≤ p d x := fun d x => prod_nonneg fun j _ => r0 j d _
  have b0 : ∀ d x, 0 ≤ b d x := fun d x => prod_nonneg fun j _ => l0 j d _
  have a0 : ∀ d x, 0 ≤ min 1 (g₀ * p d x) := fun d x => le_min zero_le_one (mul_nonneg hg₀ (p0 d x))
  have am : ∀ d, Measurable fun x => min 1 (g₀ * p d x) := fun d => measurable_const.min ((pm d).const_mul g₀)
  have cut := fun j d => cut_bounds (M.stateDist j) (hr j d) (r0 j d) hg hs hμ0 (M.ratio_mean j d h) (hm j d)
  have cut₀ := fun d => cut_bounds (Measure.pi M.stateDist) (pm d) (p0 d) (μ := μ₀ ^ #S) hg₀ hs₀ (by positivity) (by
      simp_rw [p, ENNReal.ofReal_prod_of_nonneg fun j _ => r0 j d _]
      rw [pp S fun j => (hr j d).ennreal_ofReal]
      simp [M.ratio_mean _ d h]) (by
      simp_rw [p, ← prod_pow, ENNReal.ofReal_prod_of_nonneg fun j _ => pow_nonneg (r0 j d _) _]
      rw [pp S fun j => ((hr j d).pow_const _).ennreal_ofReal, ENNReal.ofReal_pow hμ₀, ← prod_const]
      exact prod_le_prod' fun j _ => hm₀ j d)
  have two : ∀ d {f : ℝ → ℝ≥0∞}, Measurable f → ∫⁻ x, f (p d x) * ENNReal.ofReal (b d x) ∂Measure.pi M.stateDist =
      (∫⁻ x, f (p d x) ∂Measure.pi M.stateDist) * ∫⁻ x, ENNReal.ofReal (b d x) ∂Measure.pi M.stateDist := fun d f hf =>
    lintegral_two M.stateDist S (hf.comp (pm d)) (bm d).ennreal_ofReal
      (fun x y e => congrArg f (prod_congr rfl fun i hi => by rw [e i hi]))
      fun x y e => congrArg ENNReal.ofReal (prod_congr rfl fun i hi => by rw [e i (mem_compl.1 hi)])
  have hp : ∀ d, ∫⁻ x, ENNReal.ofReal (M.acc d x) ∂M.playDist (fun _ => honest) d =
      (∫⁻ x, ENNReal.ofReal (min 1 (g₀ * p d x)) ∂Measure.pi M.stateDist) *
        ∫⁻ x, ENNReal.ofReal (b d x) ∂Measure.pi M.stateDist := fun d => by
    rw [Model.playDist_honest, ← two d (f := fun t => ENNReal.ofReal (min 1 (g₀ * t))) (by fun_prop)]
    exact lintegral_congr fun x => by rw [hl, ENNReal.ofReal_mul (a0 d x)]
  refine ⟨fun j => ?_, Model.le_mean fun d => ?_⟩
  swap
  · rw [hp]
    refine mul_le_mul' (cut₀ d).1 ?_
    simp_rw [b, ENNReal.ofReal_prod_of_nonneg fun j _ => l0 j d _]
    rw [pp Sᶜ fun j => (lm j d).ennreal_ofReal, ← prod_const]
    exact prod_le_prod' fun j _ => (cut j d).1
  by_cases hj : j ∈ S
  · let c : D → (Fin T → State R n) → ℝ := fun d x => g₀ * ∏ i ∈ S.erase j, M.ratio i d (x i)
    have cm : ∀ d, Measurable (c d) := fun d =>
      (Finset.measurable_prod _ fun i _ => (hr i d).comp (measurable_pi_apply i)).const_mul g₀
    have hu : ∀ d x a, g₀ * p d (update x j a) = c d x * M.ratio j d a := fun d x a => by
      simp only [p, c]
      rw [← prod_erase_mul _ _ hj, update_self, ← mul_assoc,
        prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]]
    have hb : ∀ d x a, b d (update x j a) = b d x := fun d x a =>
      prod_congr rfl fun i hi => by rw [update_of_ne (by rintro rfl; exact mem_compl.1 hi hj)]
    refine ⟨fun d q => b d q.1 * c d q.1 * M.pieceDensity j q.2, fun d => (((bm d).comp measurable_fst).mul
      ((cm d).comp measurable_fst)).mul ((M.measurable_pieceDensity j).comp measurable_snd),
      Model.mean_le_mul fun d => ?_⟩
    have hf : Measurable fun t : ℝ => ENNReal.ofReal (hell (min 1 (g₀ * t)) (g₀ * t)) :=
      measurable_hell (by fun_prop) (by fun_prop)
    have hm2 : Measurable fun x => ENNReal.ofReal (hell (min 1 (g₀ * p d x)) (g₀ * p d x)) * ENNReal.ofReal (b d x) :=
      (hf.comp (pm d)).mul (bm d).ennreal_ofReal
    have e := lintegral_update M.stateDist j (M.stateDist j) hm2
    rw [update_eq_self] at e
    replace e := e.trans (lintegral_lintegral_swap (f := fun x a => ENNReal.ofReal
      (hell (min 1 (g₀ * p d (update x j a))) (g₀ * p d (update x j a))) * ENNReal.ofReal (b d (update x j a)))
      (hm2.comp measurable_update').aemeasurable).symm
    simp only
    simp_rw [fun x => Model.error_at h j d x (b0 d x) (g := c d x) fun a => by
      rw [hl]; change min 1 (g₀ * p d _) * b d _ = _; rw [hu, hb, mul_comm]]
    rw [hp, Model.playDist_honest, ← mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_left ((cut₀ d).2.trans ((ENNReal.ofReal_le_ofReal he₀).trans
      ((ENNReal.ofReal_mul hε).trans_le (mul_le_mul_right (cut₀ d).1 _)))) _)
    rw [← two d hf, e]
    refine lintegral_congr fun x => ?_
    simp_rw [hu, hb]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  · have hj' : j ∈ Sᶜ := mem_compl.2 hj
    let c : D → (Fin T → State R n) → ℝ := fun d x =>
      min 1 (g₀ * p d x) * ∏ i ∈ Sᶜ.erase j, min 1 (g * M.ratio i d (x i))
    have c0 : ∀ d x, 0 ≤ c d x := fun d x => mul_nonneg (a0 d x) (prod_nonneg fun i _ => l0 i d _)
    have cm : ∀ d, Measurable (c d) := fun d =>
      (am d).mul (Finset.measurable_prod _ fun i _ => (lm i d).comp (measurable_pi_apply i))
    have ha : ∀ d x a, M.acc d (update x j a) = c d x * min 1 (g * M.ratio j d a) := fun d x a => by
      simp only [c, p]
      rw [hl, ← prod_erase_mul _ _ hj', update_self, ← mul_assoc,
        prod_congr rfl fun i hi => by rw [update_of_ne (by rintro rfl; exact hj hi)],
        prod_congr (s₁ := Sᶜ.erase j) rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]]
    refine ⟨fun d q => c d q.1 * g * M.pieceDensity j q.2, fun d => (((cm d).comp measurable_fst).mul_const g).mul
      ((M.measurable_pieceDensity j).comp measurable_snd), Model.mean_le_mul fun d => ?_⟩
    have e := Model.pass_update j d ht M.allowed_honest (M.allowed_honest j)
    rw [update_eq_self] at e
    simp only [honest, cond_univ, Model.given, ha, ENNReal.ofReal_mul (c0 d _)] at e
    simp_rw [lintegral_mul_const _ (cm d).ennreal_ofReal] at e
    simp only
    rw [e, lintegral_const_mul _ (lm j d).ennreal_ofReal]
    simp_rw [fun x => Model.error_at h j d x (c0 d x) (ha d x)]
    rw [lintegral_mul_const _ (cm d).ennreal_ofReal, mul_left_comm]
    refine mul_le_mul_right ((cut j d).2.trans ((ENNReal.ofReal_le_ofReal he).trans ?_)) _
    rw [ENNReal.ofReal_mul hε]; exact mul_le_mul_right (cut j d).1 _

end LowerBounds.Reject.Talk
