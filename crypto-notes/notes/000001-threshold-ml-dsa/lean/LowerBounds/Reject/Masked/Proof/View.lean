import LowerBounds.Reject.Masked.Proof.Tens
import LowerBounds.Reject.Gauss.Proof.Vector
/-! # The density of the shown sum on a pass, in explicit form -/
noncomputable section
namespace LowerBounds.Reject.Masked.View
open MeasureTheory ProbabilityTheory Real Finset Function
open LowerBounds.Reject.Gauss (Vec hell)
open scoped ENNReal NNReal

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D]

/-- The distribution of one piece. -/
def piece (S : Model T R n M D) : Measure (Vec R n) :=
  Measure.pi fun rk => gaussianReal 0 (S.width rk.1 ^ 2 / T).toNNReal

instance (S : Model T R n M D) : IsProbabilityMeasure (piece S) := by unfold piece; infer_instance

instance (S : Model T R n M D) : IsProbabilityMeasure S.pieces := by unfold Model.pieces; infer_instance

instance (S : Model T R n M D) : IsProbabilityMeasure S.hidden := by unfold Model.hidden; infer_instance

theorem pieces_eq (S : Model T R n M D) : S.pieces = Measure.pi fun _ => piece S := rfl

/-- The density of one piece. -/
def pieceDens (S : Model T R n M D) (w : Vec R n) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ rk, gaussianPDFReal 0 (S.width rk.1 ^ 2 / T).toNNReal (w rk))

theorem measurable_pieceDens (S : Model T R n M D) : Measurable (pieceDens S) := by
  unfold pieceDens
  exact (Finset.measurable_prod _ fun rk _ => (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply rk)).ennreal_ofReal

theorem var_ne (S : Model T R n M D) (hw : ∀ r, 0 < S.width r) (h : Fin T) (r : Fin R) :
    (S.width r ^ 2 / T).toNNReal ≠ 0 := by
  have hT : (0 : ℝ) < T := by exact_mod_cast h.pos
  have := hw r
  exact (Real.toNNReal_pos.2 (by positivity)).ne'

theorem piece_eq (S : Model T R n M D) (hw : ∀ r, 0 < S.width r) (h : Fin T) :
    piece S = volume.withDensity (pieceDens S) :=
  Gauss.pi_density _ fun rk => var_ne S hw h rk.1

/-- A bound on the density of one piece. -/
def top (S : Model T R n M D) : ℝ := ∏ rk : Fin R × Fin n, (√(2 * π * (S.width rk.1 ^ 2 / T).toNNReal))⁻¹

theorem pieceDens_le (S : Model T R n M D) (w : Vec R n) : pieceDens S w ≤ ENNReal.ofReal (top S) :=
  ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun _ _ => gaussianPDFReal_nonneg _ _ _) fun rk _ =>
    mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (by
      rw [neg_div]; exact neg_nonpos.2 (by positivity))))

/-- The same model with the test that always passes. -/
def always (S : Model T R n M D) : Model T R n M D := { S with acc := fun _ _ _ => 1 }

theorem always_ok {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) : (always S).Ok τ :=
  ⟨hS.1, hS.2.1, measurable_const, fun _ _ _ => le_rfl, hS.2.2.2.2⟩

/-- The piece of signer `h` that makes the shown sum `z`, beside the other pieces in `w`. -/
def solve (S : Model T R n M D) (h : Fin T) (d : D) (E : Fin M → Vec R n) (w : Fin T → Vec R n) (z : Vec R n) : Vec R n :=
  z - S.shown d E (update w h 0)

/-- The density of the shown sum on a pass, given all pieces in `w` but that of signer `h`. -/
def cell (S : Model T R n M D) (h : Fin T) (d : D) (E : Fin M → Vec R n) (w : Fin T → Vec R n) (z : Vec R n) : ℝ≥0∞ :=
  pieceDens S (solve S h d E w z) * S.acc d E (update w h (solve S h d E w z))

/-- The density of the shown sum on a pass, given the pieces outside `A`, for a signer `h` in `A`. -/
def dens (S : Model T R n M D) (A : Finset (Fin T)) (h : Fin T) (d : D) (E : Fin M → Vec R n) (x : Fin T → Vec R n)
    (z : Vec R n) : ℝ≥0∞ :=
  ∫⁻ y, cell S h d E (A.piecewise y x) z ∂S.pieces

theorem measurable_shown {S : Model T R n M D} (hc : ∀ a b, Measurable fun d => S.chal d a b) :
    Measurable fun p : D × (Fin M → Vec R n) × (Fin T → Vec R n) => S.shown p.1 p.2.1 p.2.2 := by
  refine measurable_pi_iff.2 fun rk => ?_
  simp only [Model.shown, comb, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Measurable.add (by fun_prop) (Finset.measurable_sum _ fun k _ => ((hc _ _).comp measurable_fst).mul (by fun_prop))

theorem measurable_piecewise {X : Type} [MeasurableSpace X] (A : Finset (Fin T)) :
    Measurable fun p : (Fin T → X) × (Fin T → X) => A.piecewise p.2 p.1 := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i ∈ A
  · simp only [Finset.piecewise_eq_of_mem _ _ _ hi]; fun_prop
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ hi]; fun_prop

/-- Entries in `A` from one draw and the rest from another form one draw. -/
theorem preserving_piecewise {X : Type} [MeasurableSpace X] (μ : Fin T → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Finset (Fin T)) : MeasurePreserving (fun p : (Fin T → X) × (Fin T → X) => A.piecewise p.2 p.1)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  refine ⟨measurable_piecewise A, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (measurable_piecewise A) (MeasurableSet.univ_pi hs)]
  have e : (fun p : (Fin T → X) × (Fin T → X) => A.piecewise p.2 p.1) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => if i ∈ A then Set.univ else s i) ×ˢ Set.univ.pi fun i => if i ∈ A then s i else Set.univ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ← forall_and]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ A <;> simp [hi]
  rw [e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ A <;> simp [hi]

theorem lintegral_piecewise (S : Model T R n M D) (A : Finset (Fin T)) {f : (Fin T → Vec R n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f (A.piecewise y x) ∂S.pieces ∂S.pieces = ∫⁻ y, f y ∂S.pieces := by
  rw [pieces_eq, ← (preserving_piecewise (fun _ => piece S) A).lintegral_comp hf,
    lintegral_prod (fun p : (Fin T → Vec R n) × (Fin T → Vec R n) => f (A.piecewise p.2 p.1))
      (hf.comp (measurable_piecewise A)).aemeasurable]

section
variable {S : Model T R n M D} {τ : ℝ} {X : Type} [MeasurableSpace X] {d : X → D} {E : X → Fin M → Vec R n}
  {w : X → Fin T → Vec R n} {z : X → Vec R n}

theorem meas_acc (hS : S.Ok τ) (hd : Measurable d) (hE : Measurable E) (hw : Measurable w) :
    Measurable fun x => (S.acc (d x) (E x) (w x) : ℝ≥0∞) :=
  (hS.2.2.1.comp (hd.prodMk (hE.prodMk hw))).coe_nnreal_ennreal

theorem meas_shown (hS : S.Ok τ) (hd : Measurable d) (hE : Measurable E) (hw : Measurable w) :
    Measurable fun x => S.shown (d x) (E x) (w x) :=
  (measurable_shown hS.2.1).comp (hd.prodMk (hE.prodMk hw))

theorem meas_piecewise (A : Finset (Fin T)) {w' : X → Fin T → Vec R n} (hw : Measurable w) (hw' : Measurable w') :
    Measurable fun x => A.piecewise (w x) (w' x) :=
  (measurable_piecewise A).comp (hw'.prodMk hw)

theorem meas_update (h : Fin T) (hw : Measurable w) (hz : Measurable z) : Measurable fun x => update (w x) h (z x) :=
  measurable_update'.comp (hw.prodMk hz)

theorem meas_solve (hS : S.Ok τ) (h : Fin T) (hd : Measurable d) (hE : Measurable E) (hw : Measurable w)
    (hz : Measurable z) : Measurable fun x => solve S h (d x) (E x) (w x) (z x) :=
  hz.sub (meas_shown hS hd hE (meas_update h hw measurable_const))

theorem meas_cell (hS : S.Ok τ) (h : Fin T) (hd : Measurable d) (hE : Measurable E) (hw : Measurable w)
    (hz : Measurable z) : Measurable fun x => cell S h (d x) (E x) (w x) (z x) :=
  ((measurable_pieceDens S).comp (meas_solve hS h hd hE hw hz)).mul
    (meas_acc hS hd hE (meas_update h hw (meas_solve hS h hd hE hw hz)))

theorem meas_dens (hS : S.Ok τ) (A : Finset (Fin T)) (h : Fin T) (hd : Measurable d) (hE : Measurable E)
    (hw : Measurable w) (hz : Measurable z) : Measurable fun x => dens S A h (d x) (E x) (w x) (z x) :=
  Measurable.lintegral_prod_right' (f := fun q : X × (Fin T → Vec R n) =>
    cell S h (d q.1) (E q.1) (A.piecewise q.2 (w q.1)) (z q.1))
    (meas_cell hS h (hd.comp measurable_fst) (hE.comp measurable_fst)
      (meas_piecewise A measurable_snd (hw.comp measurable_fst)) (hz.comp measurable_fst))

end

theorem measurable_dens {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) (A : Finset (Fin T)) (h : Fin T) :
    Measurable fun p : D × (Fin M → Vec R n) × (Fin T → Vec R n) × Vec R n => dens S A h p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  meas_dens hS A h measurable_fst measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd

theorem dens_le_always {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) (A : Finset (Fin T)) (h : Fin T) (d : D)
    (E : Fin M → Vec R n) (x : Fin T → Vec R n) (z : Vec R n) : dens S A h d E x z ≤ dens (always S) A h d E x z :=
  lintegral_mono fun _ => mul_le_mul_right (ENNReal.coe_le_coe.2 (hS.2.2.2.1 _ _ _)) _

theorem dens_le_top {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) (A : Finset (Fin T)) (h : Fin T) (d : D)
    (E : Fin M → Vec R n) (x : Fin T → Vec R n) (z : Vec R n) : dens S A h d E x z ≤ ENNReal.ofReal (top S) := by
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (top S)) fun y => ?_).trans (by simp)
  exact (mul_le_mul' (pieceDens_le S _) (ENNReal.coe_le_one_iff.2 (hS.2.2.2.1 _ _ _))).trans_eq (mul_one _)

theorem dens_ne_top {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) (A : Finset (Fin T)) (h : Fin T) (d : D)
    (E : Fin M → Vec R n) (x : Fin T → Vec R n) (z : Vec R n) : dens S A h d E x z ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (dens_le_top hS A h d E x z)

theorem shown_update (S : Model T R n M D) (h : Fin T) (d : D) (E : Fin M → Vec R n) (w : Fin T → Vec R n) (a : Vec R n) :
    S.shown d E (update w h a) = a + S.shown d E (update w h 0) := by
  simp only [Model.shown, Finset.sum_update_of_mem (mem_univ h), zero_add, add_assoc]

theorem shown_solve (S : Model T R n M D) (h : Fin T) (d : D) (E : Fin M → Vec R n) (w : Fin T → Vec R n) (z : Vec R n) :
    S.shown d E (update w h (solve S h d E w z)) = z := by
  rw [shown_update, solve, sub_add_cancel]

/-- One piece against the sum that it makes. -/
theorem lintegral_solve {S : Model T R n M D} (hw : ∀ r, 0 < S.width r) (h : Fin T) (d : D) (E : Fin M → Vec R n)
    (w : Fin T → Vec R n) {f : Vec R n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂piece S = ∫⁻ z, pieceDens S (solve S h d E w z) * f (solve S h d E w z) := by
  rw [piece_eq S hw h, lintegral_withDensity_eq_lintegral_mul _ (measurable_pieceDens S) hf]
  exact (lintegral_sub_right_eq_self (fun a => pieceDens S a * f a) _).symm

/-- The density against a function of the shown sum. -/
theorem lintegral_dens {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) {A : Finset (Fin T)} {h : Fin T} (hA : h ∈ A) (d : D)
    (E : Fin M → Vec R n) (x : Fin T → Vec R n) {φ : Vec R n → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, dens S A h d E x z * φ z =
      ∫⁻ y, S.acc d E (A.piecewise y x) * φ (S.shown d E (A.piecewise y x)) ∂S.pieces := by
  have hf : ∀ {X : Type} [MeasurableSpace X] {w : X → Fin T → Vec R n}, Measurable w →
      Measurable fun q => (S.acc d E (w q) : ℝ≥0∞) * φ (S.shown d E (w q)) := fun hw =>
    (meas_acc hS measurable_const measurable_const hw).mul (hφ.comp (meas_shown hS measurable_const measurable_const hw))
  have e := Gauss.lintegral_update (fun _ : Fin T => piece S) h (piece S)
    (hf (meas_piecewise A measurable_id (measurable_const (a := x))))
  rw [update_eq_self] at e
  have pu : ∀ y a, A.piecewise (update y h a) x = update (A.piecewise y x) h a := fun y a => by
    ext1 i
    by_cases hi : i = h
    · subst hi; simp [hA]
    · by_cases hi' : i ∈ A <;> simp [hi, hi']
  simp only [id, pu] at e
  have e2 : ∀ z, dens S A h d E x z * φ z = ∫⁻ y, cell S h d E (A.piecewise y x) z * φ z ∂S.pieces := fun z =>
    (lintegral_mul_const _ (meas_cell hS h measurable_const measurable_const
      (meas_piecewise A measurable_id measurable_const) measurable_const)).symm
  simp_rw [e2]
  rw [lintegral_lintegral_swap (f := fun z y => cell S h d E (A.piecewise y x) z * φ z)
    ((meas_cell hS h measurable_const measurable_const (meas_piecewise A measurable_snd measurable_const)
      measurable_fst).mul (hφ.comp measurable_fst)).aemeasurable, pieces_eq, e,
    lintegral_lintegral_swap (f := fun a y => (S.acc d E (update (A.piecewise y x) h a) : ℝ≥0∞) *
      φ (S.shown d E (update (A.piecewise y x) h a)))
      (hf (meas_update h (meas_piecewise A measurable_snd measurable_const) measurable_fst)).aemeasurable]
  refine lintegral_congr fun y => ?_
  rw [lintegral_solve hS.2.2.2.2.1 h d E (A.piecewise y x) (hf (measurable_update (A.piecewise y x) (a := h)))]
  simp only [cell, shown_solve, mul_assoc]

theorem passDist_eq {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) {A : Finset (Fin T)} {h : Fin T} (hA : h ∈ A) (d : D)
    (E : Fin M → Vec R n) (x : Fin T → Vec R n) : S.passDist A d E x = volume.withDensity (dens S A h d E x) := by
  have hs : Measurable fun y => S.shown d E (A.piecewise y x) :=
    meas_shown hS measurable_const measurable_const (meas_piecewise A measurable_id measurable_const)
  ext s hm
  rw [Model.passDist, Measure.map_apply hs hm, withDensity_apply _ (hs hm), withDensity_apply _ hm,
    ← lintegral_indicator hm, ← lintegral_indicator (hs hm)]
  have := lintegral_dens hS hA d E x (measurable_one.indicator hm)
  refine Eq.trans (lintegral_congr fun y => ?_) (this.symm.trans (lintegral_congr fun z => ?_))
  · by_cases hy : S.shown d E (A.piecewise y x) ∈ s <;> simp [Set.indicator, hy]
  · by_cases hz : z ∈ s <;> simp [Set.indicator, hz]

theorem rnDeriv_passDist {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) {A : Finset (Fin T)} {h : Fin T} (hA : h ∈ A) (d : D)
    (E : Fin M → Vec R n) (x : Fin T → Vec R n) : (S.passDist A d E x).rnDeriv volume =ᵐ[volume] dens S A h d E x := by
  rw [passDist_eq hS hA]
  exact Measure.rnDeriv_withDensity _
    (meas_dens hS A h measurable_const measurable_const measurable_const measurable_id)

/-- The error of a simulation, with the explicit density. -/
theorem simError_eq {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) {A : Finset (Fin T)} {h : Fin T} (hA : h ∈ A)
    (ψ : Fin M → ℝ) (G : D × (Fin M → Vec R n) × (Fin T → Vec R n) × Vec R n → ℝ) : S.simError A ψ G =
      ∫⁻ d, ∫⁻ x, ∫⁻ E, ∫⁻ z, ENNReal.ofReal (hell (dens S A h d E x z).toReal (G (d, off ψ E, x, z)))
        ∂volume ∂S.hidden ∂S.pieces ∂S.data :=
  lintegral_congr fun d => lintegral_congr fun x => lintegral_congr fun E =>
    lintegral_congr_ae ((rnDeriv_passDist hS hA d E x).mono fun z hz => by simp only [hz])

theorem measurable_off (ψ : Fin M → ℝ) : Measurable (off (R := R) (n := n) ψ) := by
  refine measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun rk => ?_
  simp only [off, comb, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  fun_prop

end LowerBounds.Reject.Masked.View
