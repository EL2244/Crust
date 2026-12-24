import LowerBounds.Reject.Checked.Statement
import LowerBounds.Reject.Gauss.Proof.Step
/-! # All parties as one

We write a mean over all honest states as an integral over all responses and key parts, and turn the simulation of
party `j`'s response into a function of all responses and key parts that does not read `j`'s key part. -/
noncomputable section
namespace LowerBounds.Reject.Checked
open MeasureTheory ProbabilityTheory Real Set Function LowerBounds.Reject.Gauss
open scoped ENNReal NNReal

theorem pi_withDensity {ι X : Type*} [Fintype ι] [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)] {f : ι → X → ℝ} (hi : ∀ i, Integrable (f i)) (h0 : ∀ i x, 0 ≤ f i x)
    (hμ : ∀ i, μ i = volume.withDensity fun x => ENNReal.ofReal (f i x)) :
    Measure.pi μ = volume.withDensity fun y => ENNReal.ofReal (∏ i, f i (y i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h1 : ∀ y : ι → X, (univ.pi s).indicator (fun y => ENNReal.ofReal (∏ i, f i (y i))) y =
      ENNReal.ofReal (∏ i, (s i).indicator (f i) (y i)) := fun y => by
    by_cases hy : y ∈ univ.pi s
    · rw [indicator_of_mem hy]; congr 1
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hy i trivial) _).symm
    · rw [indicator_of_notMem hy]
      obtain ⟨i, hi⟩ : ∃ i, y i ∉ s i := by simpa using hy
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), ENNReal.ofReal_zero]
  have h2 : ∀ i x, 0 ≤ (s i).indicator (f i) x := fun i x => indicator_nonneg (fun _ _ => h0 i _) _
  simp_rw [h1]
  have hi' : Integrable (fun y : ι → X => ∏ i, (s i).indicator (f i) (y i)) volume :=
    Integrable.fintype_prod fun i => (hi i).indicator (hs i)
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun y => Finset.prod_nonneg fun i _ => h2 i _),
    integral_fintype_prod_volume_eq_prod (fun i => (s i).indicator (f i)),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h2 i)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [integral_indicator (hs i), hμ i, withDensity_apply _ (hs i),
      ofReal_integral_eq_lintegral_ofReal (hi i).integrableOn (ae_of_all _ (h0 i))]

/-- A sum of independent centred Gaussians is Gaussian. -/
theorem map_sum {ι U : Type*} [Fintype ι] [MeasurableSpace U] (μ : ι → Measure U) [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → U → ℝ} (hX : ∀ i, Measurable (X i)) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, (μ i).map (X i) = gaussianReal 0 (v i).toNNReal) :
    (Measure.pi μ).map (fun u => ∑ i, X i (u i)) = gaussianReal 0 (∑ i, v i).toNNReal := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply_real, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop), charFun_gaussianReal]
  have : ∀ u : ι → U, Complex.exp (t * ((∑ i, X i (u i) : ℝ) : ℂ) * Complex.I) =
      ∏ i, Complex.exp ((t : ℂ) * (X i (u i) : ℂ) * Complex.I) := fun u => by
    rw [← Complex.exp_sum]; congr 1; push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [this]
  rw [integral_fintype_prod_eq_prod (fun i (x : U) => Complex.exp ((t : ℂ) * (X i x : ℂ) * Complex.I))]
  have e : ∀ i, ∫ x, Complex.exp ((t : ℂ) * (X i x : ℂ) * Complex.I) ∂μ i = charFun ((μ i).map (X i)) t := fun i => by
    rw [charFun_apply_real, integral_map (hX i).aemeasurable (by fun_prop)]
  simp_rw [e, h, charFun_gaussianReal]
  rw [← Complex.exp_sum, Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => hv i)]
  congr 1; push_cast
  simp only [mul_zero, zero_mul, zero_sub, Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div,
    Real.coe_toNNReal _ (hv _)]

theorem hell_mul {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) : hell (c * a) (c * b) = c * hell a b := by
  rw [hell, hell, sqrt_mul hc, sqrt_mul hc, ← mul_sub, mul_pow, sq_sqrt hc]

variable {T R n : ℕ} {D : Type} (M : Model T R n D) (d : D)

/-- The states that give the responses `z` under the key parts `u`. -/
def back (z u : Fin T → Vec R n) : Fin T → State R n := fun i => (u i, z i - M.mul d (u i))

/-- The joint density of the nonce pieces. -/
def dens (y : Fin T → Vec R n) : ℝ := ∏ i, M.pieceDensity i (y i)

/-- The joint density of the responses `z` on a pass, under the key parts `u`. -/
def joint (z u : Fin T → Vec R n) : ℝ := dens M (fun i => z i - M.mul d (u i)) * M.acc d (back M d z u)

theorem dens_nonneg (y : Fin T → Vec R n) : 0 ≤ dens M y := Finset.prod_nonneg fun i _ => M.pieceDensity_nonneg i _

theorem pieceDensity_pos (h : M.PiecesOk) (j : Fin T) (y : Vec R n) : 0 < M.pieceDensity j y :=
  Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (M.pieceVar_ne j h i.1)

theorem measurable_dens : Measurable (dens M) :=
  Finset.measurable_prod _ fun i _ => (M.measurable_pieceDensity i).comp (measurable_pi_apply i)

theorem measurable_piece : Measurable fun p : (Fin T → Vec R n) × (Fin T → Vec R n) =>
    fun i => p.1 i - M.mul d (p.2 i) :=
  measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).sub
    ((M.measurable_mul d).comp ((measurable_pi_apply i).comp measurable_snd))

theorem measurable_back : Measurable fun p : (Fin T → Vec R n) × (Fin T → Vec R n) => back M d p.1 p.2 :=
  measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_snd).prodMk
    ((measurable_pi_apply i).comp (measurable_piece M d))

theorem measurable_joint (ht : M.TestOk) :
    Measurable fun p : (Fin T → Vec R n) × (Fin T → Vec R n) => joint M d p.1 p.2 :=
  ((measurable_dens M).comp (measurable_piece M d)).mul ((ht d).1.comp (measurable_back M d))

theorem play_honest : M.playDist (fun _ => honest) d = Measure.pi M.stateDist := by
  simp [Model.playDist, honest]

theorem lintegral_pieces (h : M.PiecesOk) {f : (Fin T → Vec R n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂Measure.pi M.pieceDist = ∫⁻ y, ENNReal.ofReal (dens M y) * f y := by
  rw [pi_withDensity M.pieceDist (f := M.pieceDensity)
    (fun i => Integrable.fintype_prod fun rk => integrable_gaussianPDFReal 0 (M.pieceVar i rk.1))
    M.pieceDensity_nonneg
    fun i => pi_density (fun rk : Fin R × Fin n => M.pieceVar i rk.1) fun rk => M.pieceVar_ne i h rk.1]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_dens M).ennreal_ofReal hf

/-- A mean over all honest states, as an integral over responses and key parts. -/
theorem lintegral_states (h : M.PiecesOk) {f : (Fin T → State R n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂Measure.pi M.stateDist = ∫⁻ z, ∫⁻ u, ENNReal.ofReal (dens M fun i => z i - M.mul d (u i)) *
      f (back M d z u) ∂Measure.pi M.keyDist := by
  have hm : Measurable fun p : (Fin T → Vec R n) × (Fin T → Vec R n) =>
      ENNReal.ofReal (dens M fun i => p.1 i - M.mul d (p.2 i)) * f (back M d p.1 p.2) :=
    ((measurable_dens M).comp (measurable_piece M d)).ennreal_ofReal.mul (hf.comp (measurable_back M d))
  have hz : Measurable fun p : (Fin T → Vec R n) × (Fin T → Vec R n) => f fun i => (p.1 i, p.2 i) :=
    hf.comp (by fun_prop)
  have e := (measurePreserving_arrowProdEquivProdArrow (Vec R n) (Vec R n) (Fin T) M.keyDist M.pieceDist).lintegral_comp hz
  rw [lintegral_lintegral_swap (f := fun z u => ENNReal.ofReal (dens M fun i => z i - M.mul d (u i)) *
    f (back M d z u)) hm.aemeasurable]
  refine Eq.trans e ?_
  rw [lintegral_prod _ hz.aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [lintegral_pieces M h (f := fun y => f fun i => (u i, y i)) (hz.comp measurable_prodMk_left)]
  exact (lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (dens M y) * f fun i => (u i, y i))
    fun i => M.mul d (u i)).symm

theorem pass_eq (ht : M.TestOk) (h : M.PiecesOk) : ∫⁻ x, ENNReal.ofReal (M.acc d x) ∂M.playDist (fun _ => honest) d =
    ∫⁻ z, ∫⁻ u, ENNReal.ofReal (joint M d z u) ∂Measure.pi M.keyDist := by
  rw [play_honest, lintegral_states M d h (ht d).1.ennreal_ofReal]
  simp only [joint, ENNReal.ofReal_mul (dens_nonneg M _)]

/-- The simulation of party `j`'s response, carried to all responses, with `a` for its coins. -/
def lifted (j : Fin T) (G : (Fin T → State R n) × Vec R n → ℝ) (a : State R n) (z u : Fin T → Vec R n) : ℝ :=
  (∏ i ∈ Finset.univ.erase j, M.pieceDensity i (z i - M.mul d (u i))) * G (update (back M d z u) j a, z j)

theorem lifted_update (j : Fin T) (G : (Fin T → State R n) × Vec R n → ℝ) (a : State R n) (z u : Fin T → Vec R n)
    (b : Vec R n) : lifted M d j G a z (update u j b) = lifted M d j G a z u := by
  unfold lifted
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]
  · congr 2
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [back, update_of_ne hi]

theorem measurable_lifted (j : Fin T) {G : (Fin T → State R n) × Vec R n → ℝ} (hG : Measurable G) (a : State R n) :
    Measurable fun p : (Fin T → Vec R n) × (Fin T → Vec R n) => lifted M d j G a p.1 p.2 :=
  (Finset.measurable_prod _ fun i _ => (M.measurable_pieceDensity i).comp
    ((measurable_pi_apply i).comp (measurable_piece M d))).mul
    (hG.comp ((measurable_update_left.comp (measurable_back M d)).prodMk ((measurable_pi_apply j).comp measurable_fst)))

/-- The error as a function of the states. -/
def stateError (j : Fin T) (G : (Fin T → State R n) × Vec R n → ℝ) (a : State R n) (s : Fin T → State R n) : ℝ≥0∞ :=
  ENNReal.ofReal (hell (M.acc d s) (G (update s j a, (s j).2 + M.mul d (s j).1) / M.pieceDensity j (s j).2))

theorem measurable_stateError (ht : M.TestOk) (j : Fin T) {G : (Fin T → State R n) × Vec R n → ℝ}
    (hG : Measurable G) (a : State R n) : Measurable (stateError M d j G a) := by
  have hj : Measurable fun s : Fin T → State R n => s j := measurable_pi_apply j
  have h1 : Measurable fun s : Fin T → State R n => (update s j a, (s j).2 + M.mul d (s j).1) :=
    measurable_update_left.prodMk (hj.snd.add ((M.measurable_mul d).comp hj.fst))
  have h2 : Measurable fun s : Fin T → State R n => G (update s j a, (s j).2 + M.mul d (s j).1) := hG.comp h1
  have h3 : Measurable fun s : Fin T → State R n => M.pieceDensity j (s j).2 :=
    (M.measurable_pieceDensity j).comp hj.snd
  exact measurable_hell (ht d).1 (h2.div h3)

theorem stateError_back (h : M.PiecesOk) (j : Fin T) (G : (Fin T → State R n) × Vec R n → ℝ) (a : State R n)
    (z u : Fin T → Vec R n) : ENNReal.ofReal (hell (joint M d z u) (lifted M d j G a z u)) =
      ENNReal.ofReal (dens M fun i => z i - M.mul d (u i)) * stateError M d j G a (back M d z u) := by
  have hp := pieceDensity_pos M h j (z j - M.mul d (u j))
  rw [stateError, ← ENNReal.ofReal_mul (dens_nonneg M _), ← hell_mul (dens_nonneg M _), joint]
  congr 2
  simp only [lifted, dens, back, sub_add_cancel]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]; field_simp

theorem stateError_update (h : M.PiecesOk) (j : Fin T) (G : (Fin T → State R n) × Vec R n → ℝ) (a : State R n)
    (x : Fin T → State R n) (z u : Vec R n) :
    ENNReal.ofReal (M.pieceDensity j (z - M.mul d u)) * stateError M d j G a (update x j (u, z - M.mul d u)) =
      ENNReal.ofReal (hell (M.passDensity j d x u z) (G (update x j a, z))) := by
  have hp := pieceDensity_pos M h j (z - M.mul d u)
  simp only [stateError, update_idem, update_self, sub_add_cancel]
  rw [← ENNReal.ofReal_mul hp.le, ← hell_mul hp.le, mul_div_cancel₀ _ hp.ne', Model.passDensity]

theorem lifted_error (ht : M.TestOk) (h : M.PiecesOk) (j : Fin T) {G : (Fin T → State R n) × Vec R n → ℝ}
    (hG : Measurable G) (a : State R n) :
    ∫⁻ z, ∫⁻ u, ENNReal.ofReal (hell (joint M d z u) (lifted M d j G a z u)) ∂Measure.pi M.keyDist =
      ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (M.passDensity j d x u z) (G (update x j a, z)))
        ∂volume ∂M.keyDist j ∂Measure.pi M.stateDist := by
  have hH := measurable_stateError M d ht j hG a
  have h0 : Measurable fun p : (Fin T → State R n) × Vec R n => (update p.1 j a, p.2) :=
    (measurable_update_left.comp measurable_fst).prodMk measurable_snd
  have hG' : Measurable fun p : (Fin T → State R n) × Vec R n => G (update p.1 j a, p.2) := hG.comp h0
  have hE := Model.measurable_error (M := M) j d ht hG'
  have hS : Measurable fun s => ∫⁻ x, stateError M d j G a (update x j s) ∂Measure.pi M.stateDist :=
    (hH.comp measurable_update').lintegral_prod_left'
  have e := lintegral_update M.stateDist j (M.stateDist j) hH
  rw [update_eq_self, M.lintegral_stateDist j d h hS] at e
  simp_rw [stateError_back M d h]
  rw [← lintegral_states M d h hH, e]
  refine Eq.trans ?_ (swap_three (Measure.pi M.stateDist) (M.keyDist j) volume
    (h := fun x u z => ENNReal.ofReal (hell (M.passDensity j d x u z) (G (update x j a, z)))) hE).symm
  refine lintegral_congr fun z => lintegral_congr fun u => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => stateError_update M d h j G a x z u

/-- Some value of the simulation's coins does no worse than the mean. -/
theorem exists_lifted (ht : M.TestOk) (h : M.PiecesOk) (j : Fin T) {G : (Fin T → State R n) × Vec R n → ℝ}
    (hG : Measurable G) :
    ∃ a, ∫⁻ z, ∫⁻ u, ENNReal.ofReal (hell (joint M d z u) (lifted M d j G a z u)) ∂Measure.pi M.keyDist ≤
      ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (M.passDensity j d x u z) (G (x, z)))
        ∂volume ∂M.keyDist j ∂M.playDist (fun _ => honest) d := by
  have h1 : Measurable fun p : (Fin T → State R n) × Vec R n =>
      ∫⁻ z, ENNReal.ofReal (hell (M.passDensity j d p.1 p.2 z) (G (p.1, z))) :=
    (Model.measurable_error j d ht hG).lintegral_prod_right'
  have hE : Measurable fun x => ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (M.passDensity j d x u z) (G (x, z)))
      ∂volume ∂M.keyDist j := h1.lintegral_prod_right'
  have e := lintegral_update M.stateDist j (M.stateDist j) hE
  rw [update_eq_self] at e
  obtain ⟨a, ha⟩ := exists_le_lintegral (μ := M.stateDist j)
    ((hE.comp measurable_update').lintegral_prod_left' (μ := Measure.pi M.stateDist)).aemeasurable
  refine ⟨a, ?_⟩
  rw [play_honest, e, lifted_error M d ht h j hG a]
  refine le_trans (le_of_eq ?_) ha
  simp only [Function.comp, Model.passDensity, update_idem]

end LowerBounds.Reject.Checked
