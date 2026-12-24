import LowerBounds.Reject.Masked.Statement
import LowerBounds.Reject.Masked.Witness.Process
import LowerBounds.Reject.Masked.Witness.Sums
import LowerBounds.Reject.Gauss.Witness.Cut
/-! # A simulation from parts of the key

Give each signer a part of the key, and let `Λ` be the product of the ratios of the key-free densities to the true ones. A
test whose chance lies near `g Λ` has a simulation with at most that error, against each coalition to whose missing
direction the parts of its own signers are orthogonal. -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness
open MeasureTheory ProbabilityTheory Real Finset Function
open LowerBounds.Reject.Gauss (Vec hell measurable_hell)
open scoped ENNReal NNReal

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D] (S : Model T R n M D)

/-- The signers as a Gaussian model with equal pieces. Its index is the challenge matrix. -/
def gauss : Gauss.Model T R n (Matrix (Fin n) (Fin n) ℝ) where
  data := PMF.pure 0
  chal := id
  width := S.width
  share _ _ := 1 / T
  spread _ := S.spread
  acc _ _ := 0

/-- The ratio of signer `h` for the part `v`. -/
def one (v : Fin M → ℝ) (h : Fin T) (d : D) (E : Fin M → Vec R n) (y : Vec R n) : ℝ≥0 :=
  ((gauss S).ratio h (S.chal d) (comb E v, y)).toNNReal

/-- The product of the ratios. -/
def tilt (v : Fin T → Fin M → ℝ) (d : D) (E : Fin M → Vec R n) (y : Fin T → Vec R n) : ℝ≥0 := ∏ h, one S (v h) h d E (y h)

theorem pieces_eq : S.pieces = Measure.pi (gauss S).pieceDist := by
  unfold Model.pieces Gauss.Model.pieceDist Gauss.Model.pieceVar
  simp only [gauss, one_div, inv_mul_eq_div]

instance : IsProbabilityMeasure S.pieces := by unfold Model.pieces; infer_instance
instance : IsProbabilityMeasure S.hidden := by unfold Model.hidden; infer_instance

variable {S} {τ : ℝ}

theorem piecesOk (hS : S.Ok τ) : (gauss S).PiecesOk := by
  refine ⟨hS.2.2.2.2.1, fun j r => ?_, fun r => ?_⟩
  · have : (0 : ℝ) < T := by exact_mod_cast j.pos
    exact one_div_pos.2 this
  · simp only [gauss, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    exact div_self_le_one _

theorem measurable_comb (v : Fin M → ℝ) : Measurable fun E : Fin M → Vec R n => comb E v := by
  unfold comb; fun_prop

theorem measurable_shift (hS : S.Ok τ) (v : Fin M → ℝ) :
    Measurable fun p : D × (Fin M → Vec R n) => (gauss S).mul (S.chal p.1) (comb p.2 v) :=
  measurable_pi_iff.2 fun _ => Finset.measurable_sum _ fun _ _ => ((hS.2.1 _ _).comp measurable_fst).mul
    ((measurable_pi_apply _).comp ((measurable_comb v).comp measurable_snd))

theorem measurable_one (hS : S.Ok τ) (v : Fin M → ℝ) (h : Fin T) :
    Measurable fun p : D × (Fin M → Vec R n) × Vec R n => one S v h p.1 p.2.1 p.2.2 :=
  ((((gauss S).measurable_pieceDensity h).comp (measurable_snd.snd.add ((measurable_shift hS v).comp
    (measurable_fst.prodMk measurable_snd.fst)))).div
      (((gauss S).measurable_pieceDensity h).comp measurable_snd.snd)).real_toNNReal

theorem measurable_one_comp (hS : S.Ok τ) (v : Fin M → ℝ) (h : Fin T) {X : Type} [MeasurableSpace X] {f₁ : X → D}
    {f₂ : X → Fin M → Vec R n} {f₃ : X → Vec R n} (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    Measurable fun x => one S v h (f₁ x) (f₂ x) (f₃ x) := by
  simpa only [comp_def] using (measurable_one hS v h).comp (h₁.prodMk (h₂.prodMk h₃))

theorem measurable_tilt (hS : S.Ok τ) (v : Fin T → Fin M → ℝ) :
    Measurable fun p : D × (Fin M → Vec R n) × (Fin T → Vec R n) => tilt S v p.1 p.2.1 p.2.2 :=
  Finset.measurable_prod _ fun h _ => measurable_one_comp hS (v h) h measurable_fst measurable_snd.fst (by fun_prop)

theorem measurable_one' (hS : S.Ok τ) (v : Fin M → ℝ) (h : Fin T) (d : D) (E : Fin M → Vec R n) :
    Measurable fun y => (one S v h d E y : ℝ≥0∞) :=
  (measurable_one_comp hS v h measurable_const measurable_const measurable_id).coe_nnreal_ennreal

/-- The ratio moves the piece back by its shift. -/
theorem one_tilts (hS : S.Ok τ) (v : Fin M → ℝ) (h : Fin T) (d : D) (E : Fin M → Vec R n) :
    ((gauss S).pieceDist h).withDensity (fun y => one S v h d E y) =
      ((gauss S).pieceDist h).map (· - (gauss S).mul (S.chal d) (comb E v)) := by
  have hp := piecesOk hS
  have hm := measurable_one' hS v h d E
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable fun y => f (y - (gauss S).mul (S.chal d) (comb E v)) := hf.comp (measurable_id.sub_const _)
  rw [lintegral_map hf (measurable_sub_const _), lintegral_withDensity_eq_lintegral_mul _ hm hf,
    (gauss S).lintegral_pieceDist h hp (hm.mul hf), (gauss S).lintegral_pieceDist h hp hf',
    ← lintegral_sub_right_eq_self _ ((gauss S).mul (S.chal d) (comb E v))]
  refine lintegral_congr fun z => ?_
  rw [← (gauss S).density_mul_ratio h (S.chal d) hp z (comb E v),
    ENNReal.ofReal_mul ((gauss S).pieceDensity_nonneg h _), mul_assoc]
  rfl

theorem piece_ac (hS : S.Ok τ) (h : Fin T) : (gauss S).pieceDist h ≪ volume := by
  rw [Gauss.Model.pieceDist, Gauss.pi_density (fun rk : Fin R × Fin n => (gauss S).pieceVar h rk.1)
    fun i => (gauss S).pieceVar_ne h (piecesOk hS) i.1]
  exact withDensity_absolutelyContinuous _ _

theorem one_mean (hS : S.Ok τ) (v : Fin M → ℝ) (h : Fin T) (d : D) (E : Fin M → Vec R n) :
    ∫⁻ y, one S v h d E y ∂(gauss S).pieceDist h = 1 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, one_tilts hS,
    Measure.map_apply (measurable_sub_const _) MeasurableSet.univ]
  simp

theorem some_mean (hS : S.Ok τ) (v : Fin T → Fin M → ℝ) (A : Finset (Fin T)) (d : D) (E : Fin M → Vec R n) :
    ∫⁻ y, ∏ h ∈ A, (one S (v h) h d E (y h) : ℝ≥0∞) ∂Measure.pi (gauss S).pieceDist = 1 := by
  have := Gauss.lintegral_pi_prod (gauss S).pieceDist
    (f := fun h y => if h ∈ A then (one S (v h) h d E y : ℝ≥0∞) else 1) fun h => by
      by_cases hh : h ∈ A <;> simp [hh, measurable_one' hS]
  simp only [prod_ite_mem, univ_inter] at this
  rw [this]
  exact prod_eq_one fun h _ => by by_cases hh : h ∈ A <;> simp [hh, one_mean hS]

theorem tilt_mean (hS : S.Ok τ) (v : Fin T → Fin M → ℝ) (d : D) (E : Fin M → Vec R n) :
    ∫⁻ y, tilt S v d E y ∂S.pieces = 1 := by
  simp only [tilt, ENNReal.ofNNReal_finsetProd, pieces_eq]
  exact some_mean hS v univ d E

theorem comb_off {ψ v : Fin M → ℝ} (h : v ⬝ᵥ ψ = 0) (E : Fin M → Vec R n) : comb (off ψ E) v = comb E v := by
  have : ∑ k, v k * (ψ k / (ψ ⬝ᵥ ψ)) = 0 := by
    simp only [← mul_div_assoc, ← sum_div]; rw [show ∑ k, v k * ψ k = 0 from h, zero_div]
  simp only [comb, off, smul_sub, sum_sub_distrib, smul_smul, ← sum_smul, this, zero_smul, sub_zero]

theorem shown_eq {v : Fin T → Fin M → ℝ} (hv : ∑ h, v h = S.key) (A : Finset (Fin T)) (d : D) (E : Fin M → Vec R n)
    (y x : Fin T → Vec R n) : S.shown d E (A.piecewise y x) = ∑ h ∈ A, y h +
      (∑ h ∈ A, (gauss S).mul (S.chal d) (comb E (v h)) + ∑ h ∈ Aᶜ, (x h + (gauss S).mul (S.chal d) (comb E (v h)))) := by
  have e : (fun rk : Fin R × Fin n => ∑ k, S.chal d rk.2 k * comb E S.key (rk.1, k)) =
      ∑ h, (gauss S).mul (S.chal d) (comb E (v h)) := by
    funext rk
    simp only [← hv, comb, Gauss.Model.mul, gauss, id, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
    rw [sum_comm]
    exact (sum_congr rfl fun k _ => sum_comm).trans sum_comm |>.trans (sum_congr rfl fun h _ => sum_comm)
  rw [Model.shown, e, ← sum_add_sum_compl A, ← sum_add_sum_compl A fun h => (gauss S).mul _ _, sum_add_distrib,
    sum_congr rfl fun h hh => piecewise_eq_of_mem A y x hh,
    sum_congr rfl fun h hh => piecewise_eq_of_notMem A y x (mem_compl.1 hh)]
  abel

variable (S) in
/-- The simulation: the ratios of the coalition's own signers, times the density of a plain sum of the missing pieces. -/
def sim (A : Finset (Fin T)) (v : Fin T → Fin M → ℝ) (g : ℝ≥0) (d : D) (E : Fin M → Vec R n) (x : Fin T → Vec R n)
    (z : Vec R n) : ℝ≥0∞ :=
  (g * ∏ h ∈ Aᶜ, one S (v h) h d E (x h) : ℝ≥0) *
    ((Measure.pi (gauss S).pieceDist).map fun y => ∑ h ∈ A, y h + 0).rnDeriv volume
      (z - ∑ h ∈ Aᶜ, (x h + (gauss S).mul (S.chal d) (comb E (v h))))

theorem measurable_sim (hS : S.Ok τ) (A : Finset (Fin T)) (v : Fin T → Fin M → ℝ) (g : ℝ≥0) :
    Measurable fun p : D × (Fin M → Vec R n) × (Fin T → Vec R n) × Vec R n => sim S A v g p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have h1 : Measurable fun p : D × (Fin M → Vec R n) × (Fin T → Vec R n) × Vec R n =>
      ∏ h ∈ Aᶜ, one S (v h) h p.1 p.2.1 (p.2.2.1 h) :=
    Finset.measurable_prod _ fun h _ => measurable_one_comp hS (v h) h measurable_fst measurable_snd.fst (by fun_prop)
  have h2 : Measurable fun p : D × (Fin M → Vec R n) × (Fin T → Vec R n) × Vec R n =>
      p.2.2.2 - ∑ h ∈ Aᶜ, (p.2.2.1 h + (gauss S).mul (S.chal p.1) (comb p.2.1 (v h))) := by
    refine measurable_snd.snd.snd.sub (Finset.measurable_sum _ fun h _ => Measurable.add (by fun_prop) ?_)
    exact (measurable_shift hS (v h)).comp (measurable_fst.prodMk measurable_snd.fst)
  exact (h1.const_mul g).coe_nnreal_ennreal.mul ((Measure.measurable_rnDeriv _ _).comp h2)

theorem sim_off {A : Finset (Fin T)} {ψ : Fin M → ℝ} {v : Fin T → Fin M → ℝ} (ho : ∀ h, h ∉ A → v h ⬝ᵥ ψ = 0) (g : ℝ≥0)
    (d : D) (E : Fin M → Vec R n) (x : Fin T → Vec R n) : sim S A v g d (off ψ E) x = sim S A v g d E x := by
  funext z
  have e1 : ∏ h ∈ Aᶜ, one S (v h) h d (off ψ E) (x h) = ∏ h ∈ Aᶜ, one S (v h) h d E (x h) :=
    prod_congr rfl fun h hh => by rw [one, one, comb_off (ho h (mem_compl.1 hh))]
  have e2 : ∑ h ∈ Aᶜ, (x h + (gauss S).mul (S.chal d) (comb (off ψ E) (v h))) =
      ∑ h ∈ Aᶜ, (x h + (gauss S).mul (S.chal d) (comb E (v h))) :=
    sum_congr rfl fun h hh => by rw [comb_off (ho h (mem_compl.1 hh))]
  rw [sim, sim, e1, e2]

theorem near_at (hS : S.Ok τ) {A : Finset (Fin T)} (hA : A.Nonempty) {v : Fin T → Fin M → ℝ} (hv : ∑ h, v h = S.key)
    (g : ℝ≥0) (d : D) (E : Fin M → Vec R n) (x : Fin T → Vec R n) :
    ∫⁻ z, ENNReal.ofReal (hell ((S.passDist A d E x).rnDeriv volume z).toReal (sim S A v g d E x z).toReal) ≤
      ∫⁻ y, ENNReal.ofReal (hell (S.acc d E (A.piecewise y x)) (g * tilt S v d E (A.piecewise y x) : ℝ≥0)) ∂S.pieces := by
  have hy : Measurable fun y : Fin T → Vec R n => (d, E, A.piecewise y x) :=
    measurable_const.prodMk (measurable_const.prodMk ((measurable_piecewise A).comp measurable_prodMk_left))
  have ha : Measurable fun y => S.acc d E (A.piecewise y x) := by simpa only [comp_def] using hS.2.2.1.comp hy
  have ht : Measurable fun y => g * tilt S v d E (A.piecewise y x) := by
    simpa only [comp_def] using ((measurable_tilt hS v).comp hy).const_mul g
  have hs : Measurable fun y => S.shown d E (A.piecewise y x) := by
    simp only [shown_eq hv]; exact measurable_sum_add _ _
  have split : ∀ y, ((g * tilt S v d E (A.piecewise y x) : ℝ≥0) : ℝ≥0∞) =
      (g * ∏ h ∈ Aᶜ, one S (v h) h d E (x h) : ℝ≥0) * ∏ h ∈ A, (one S (v h) h d E (y h) : ℝ≥0∞) := fun y => by
    rw [tilt, ← prod_compl_mul_prod A, prod_congr rfl fun h hh => by rw [piecewise_eq_of_notMem A y x (mem_compl.1 hh)],
      prod_congr (s₁ := A) rfl fun h hh => by rw [piecewise_eq_of_mem A y x hh]]
    push_cast; ring
  have fa : ∫⁻ y, S.acc d E (A.piecewise y x) ∂S.pieces ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (lintegral_mono (g := fun _ => 1) fun y => ENNReal.coe_le_one_iff.2 (hS.2.2.2.1 _ _ _))
  have := isFiniteMeasure_withDensity fa
  have hz : Measurable fun z => sim S A v g d E x z := by
    simpa only [comp_def] using (measurable_sim hS A v g).comp (f := fun z => (d, E, x, z)) (by fun_prop)
  refine hell_map S.pieces volume hs ha ht fa ?_ (Measure.measurable_rnDeriv _ _) hz
    (Measure.withDensity_rnDeriv_eq _ _ ?_).symm ?_
  · simp only [split]
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, pieces_eq, some_mean hS, mul_one]; exact ENNReal.coe_ne_top
  · refine ((withDensity_absolutelyContinuous _ _).map hs).trans ?_
    simp only [shown_eq hv, pieces_eq]
    exact sum_ac volume _ (piece_ac hS) hA _
  · simp only [split, shown_eq hv, pieces_eq]
    exact map_tilted volume (gauss S).pieceDist (piece_ac hS) hA (fun h => measurable_one' hS (v h) h d E)
      (fun h => one_tilts hS (v h) h d E) _ _

/-- **The simulation.** Its error is at most the mean Hellinger distance between the test's chance and `g Λ`. -/
theorem near (hS : S.Ok τ) {A : Finset (Fin T)} (hA : A.Nonempty) {ψ : Fin M → ℝ} {v : Fin T → Fin M → ℝ}
    (hv : ∑ h, v h = S.key) (ho : ∀ h, h ∉ A → v h ⬝ᵥ ψ = 0) (g : ℝ≥0) : ∃ G, Measurable G ∧ S.simError A ψ G ≤
      ∫⁻ d, ∫⁻ E, ∫⁻ y, ENNReal.ofReal (hell (S.acc d E y) (g * tilt S v d E y : ℝ≥0)) ∂S.pieces ∂S.hidden ∂S.data := by
  refine ⟨fun p => (sim S A v g p.1 p.2.1 p.2.2.1 p.2.2.2).toReal, (measurable_sim hS A v g).ennreal_toReal,
    lintegral_mono fun d => ?_⟩
  have ha : Measurable fun p : (Fin M → Vec R n) × (Fin T → Vec R n) => S.acc d p.1 p.2 := by
    simpa only [comp_def] using hS.2.2.1.comp (measurable_prodMk_left (x := d))
  have ht : Measurable fun p : (Fin M → Vec R n) × (Fin T → Vec R n) => g * tilt S v d p.1 p.2 := by
    simpa only [comp_def] using ((measurable_tilt hS v).comp (measurable_prodMk_left (x := d))).const_mul g
  have he := measurable_hell ha.coe_nnreal_real ht.coe_nnreal_real
  have hw := measurable_piecewise (G := Vec R n) A
  simp only [sim_off ho]
  refine (lintegral_mono fun x => lintegral_mono fun E => near_at hS hA hv g d E x).trans (le_of_eq ?_)
  have h3 : Measurable fun p : ((Fin T → Vec R n) × (Fin M → Vec R n)) × (Fin T → Vec R n) =>
      (p.1.2, A.piecewise p.2 p.1.1) := measurable_fst.snd.prodMk (hw.comp (measurable_fst.fst.prodMk measurable_snd))
  have h4 : Measurable fun p : ((Fin T → Vec R n) × (Fin M → Vec R n)) × (Fin T → Vec R n) =>
      ENNReal.ofReal (hell (S.acc d p.1.2 (A.piecewise p.2 p.1.1)) (g * tilt S v d p.1.2 (A.piecewise p.2 p.1.1) : ℝ≥0)) := by
    simpa only [comp_def] using he.comp h3
  rw [lintegral_lintegral_swap h4.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun E => ?_
  have hE : Measurable fun y => ENNReal.ofReal (hell (S.acc d E y) (g * tilt S v d E y : ℝ≥0)) := by
    simpa only [comp_def] using he.comp (measurable_prodMk_left (x := E))
  have := lintegral_map hE hw (μ := S.pieces.prod S.pieces)
  rw [pieces_eq, map_piecewise, ← pieces_eq] at this
  rw [this, lintegral_prod _ (by simpa only [comp_def] using (hE.comp hw).aemeasurable)]

end LowerBounds.Reject.Masked.Witness
