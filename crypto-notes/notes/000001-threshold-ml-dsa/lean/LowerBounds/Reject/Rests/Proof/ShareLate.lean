import LowerBounds.Reject.Rests.Proof.Lin
import LowerBounds.Reject.Masked.Proof.ErrorLate
import LowerBounds.Reject.Masked.Proof.ErrorEarly
/-! # A function of what a coalition sees, with mean zero along what it lacks, has a small mean on passes -/
noncomputable section
namespace LowerBounds.Reject.Rests.Share
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (Vec hell)
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.ErrorLate
open scoped ENNReal NNReal InnerProductSpace

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D] {S : Model T R n M D} {τ : ℝ}

/-- The sum of the rows in `A`. -/
def total {σ : Type} (A : Finset (Fin T)) (y : Euc (Fin T × σ)) : Euc σ := WithLp.toLp 2 fun c => ∑ h ∈ A, y (h, c)

theorem measurable_total {σ : Type} [Fintype σ] (A : Finset (Fin T)) : Measurable (total (σ := σ) A) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun _ => by fun_prop)

/-- The shown sum less the pieces outside `A`, in standard units. -/
def view (S : Model T R n M D) (A : Finset (Fin T)) (x : Fin T → Vec R n) (z : Vec R n) : Euc (Fin R × Fin n) :=
  WithLp.toLp 2 fun c => (z c - ∑ h ∈ Aᶜ, x h c) / (S.width c.1 / √T)

theorem measurable_view (A : Finset (Fin T)) : Measurable fun p : (Fin T → Vec R n) × Vec R n => view S A p.1 p.2 :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun _ => by fun_prop)

theorem measurable_lin {κ : Type} [Fintype κ] (hS : S.Ok τ) (x : Euc κ) :
    Measurable fun p : D × Euc (κ × (Fin R × Fin n)) => lin (scale S) (S.chal p.1) x p.2 := by
  refine (WithLp.measurable_toLp 2 _).comp (f := fun (p : D × Euc (κ × (Fin R × Fin n))) (c : Fin R × Fin n) =>
    scale S c.1 * ∑ b, S.chal p.1 c.2 b * ⟪x, slice (c.1, b) p.2⟫_ℝ) (measurable_pi_iff.2 fun c => ?_)
  refine (Finset.measurable_sum _ fun b _ => ((hS.2.1 _ _).comp measurable_fst).mul ?_).const_mul _
  exact (continuous_const.inner ((slice (c.1, b)).continuous_of_finiteDimensional)).measurable.comp measurable_snd

theorem comb_hidden (g : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) (x : Fin M → ℝ) (c : Fin R × Fin n) :
    comb (S.hiddenOf g) x c = S.spread c.1 * ⟪lift T x, slice c g⟫_ℝ := by
  simp only [comb, Model.hiddenOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, Fintype.sum_sum_type,
    lift, Masked.slice_apply]
  simp [mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem view_true (hS : S.Ok τ) (hT : 0 < T) (A : Finset (Fin T)) (d : D) (g : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)))
    (y : Euc (Fin T × (Fin R × Fin n))) : view S A (S.piecesOf y) (S.shown d (S.hiddenOf g) (S.piecesOf y)) =
      total A y + lin (scale S) (S.chal d) (lift T S.key) g := by
  ext c
  have hw := (hS.2.2.2.2.1 c.1).ne'
  have hr : √(T : ℝ) ≠ 0 := (sqrt_pos.2 (by exact_mod_cast hT)).ne'
  simp only [view, total, Model.shown, Pi.add_apply, Finset.sum_apply, Model.piecesOf, PiLp.add_apply, lin_apply, comb_hidden,
    scale, ← mul_sum, mul_left_comm _ (S.spread c.1)]
  rw [← sum_add_sum_compl A]
  field_simp
  ring

theorem view_eq (hS : S.Ok τ) {A : Finset (Fin T)} {i : Fin T} (hi : i ∈ A) (d : D)
    (g : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) {k : Euc (Fin R × Fin n) → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ p, View.dens S A i d (S.hiddenOf g) p.1 p.2 * k (view S A p.1 p.2) ∂S.pieces.prod volume =
      ∫⁻ y, S.acc d (S.hiddenOf g) (S.piecesOf y) * k (total A y + lin (scale S) (S.chal d) (lift T S.key) g) ∂normal _ := by
  have md : Measurable fun p : (Fin T → Vec R n) × Vec R n => View.dens S A i d (S.hiddenOf g) p.1 p.2 :=
    View.meas_dens hS A i measurable_const measurable_const measurable_fst measurable_snd
  have mw : Measurable fun w => (S.acc d (S.hiddenOf g) w : ℝ≥0∞) * k (view S A w (S.shown d (S.hiddenOf g) w)) :=
    (View.meas_acc hS measurable_const measurable_const measurable_id).mul (hk.comp ((measurable_view A).comp
      (measurable_id.prodMk (View.meas_shown hS measurable_const measurable_const measurable_id))))
  have vp : ∀ x y z, view S A (A.piecewise y x) z = view S A x z := fun x y z => by
    ext c
    simp only [view]
    rw [sum_congr rfl fun h hh => by rw [piecewise_eq_of_notMem _ _ _ (mem_compl.1 hh)]]
  have e1 : ∀ x, ∫⁻ z, View.dens S A i d (S.hiddenOf g) x z * k (view S A x z) =
      ∫⁻ y, S.acc d (S.hiddenOf g) (A.piecewise y x) *
        k (view S A (A.piecewise y x) (S.shown d (S.hiddenOf g) (A.piecewise y x))) ∂S.pieces := fun x => by
    simp only [vp]
    exact View.lintegral_dens hS hi d _ x (φ := fun z => k (view S A x z))
      (hk.comp ((measurable_view A).comp measurable_prodMk_left))
  have mp : Measurable fun p : (Fin T → Vec R n) × Vec R n =>
      View.dens S A i d (S.hiddenOf g) p.1 p.2 * k (view S A p.1 p.2) := md.mul (hk.comp (measurable_view A))
  rw [lintegral_prod _ mp.aemeasurable]
  simp only [e1]
  rw [View.lintegral_piecewise S _ mw, ← S.preserving_piecesOf.lintegral_comp mw]
  simp only [view_true hS i.pos]

theorem off_mix {φ : Fin M → ℝ} (hφ : φ ⬝ᵥ φ ≠ 0) (g y : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) :
    off φ (S.hiddenOf (mix (tens _ (ℝ ∙ lift T φ)) g y)) = off φ (S.hiddenOf g) := by
  choose t ht using fun c => Submodule.mem_span_singleton.1 (mem_tens.1 (ErrorEarly.mix_sub_mem (tens _ (ℝ ∙ lift T φ)) g y) c)
  refine ErrorEarly.off_move (t := fun c => S.spread c.1 * t c) (fun k c => ?_) hφ
  have : t c * φ k = mix (tens _ (ℝ ∙ lift T φ)) g y (Sum.inl k, c) - g (Sum.inl k, c) :=
    congrArg (fun v => v (Sum.inl k)) (ht c)
  simp only [Model.hiddenOf]
  linear_combination (-S.spread c.1) * this

theorem pass_ne (hS : S.Ok τ) : S.pass ≠ ∞ := by
  have := hS.1
  exact ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono (g := fun _ => 1) fun d =>
    (lintegral_mono (g := fun _ => 1) fun E => (lintegral_mono (g := fun _ => 1) fun y =>
      ENNReal.coe_le_one_iff.2 (hS.2.2.2.1 _ _ _)).trans (by simp)).trans (by simp)).trans (by simp))

theorem late (hS : S.Ok τ) {A : Finset (Fin T)} (hA : A.Nonempty) {φ : Fin M → ℝ} (hφ : φ ⬝ᵥ φ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hk : Masked.KeyFree S (fun _ : Unit => A) (fun _ => φ) ε)
    {f : D → Euc (Fin R × Fin n) → Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)) → ℝ}
    (hf : Measurable fun p : D × Euc (Fin R × Fin n) × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)) => f p.1 p.2.1 p.2.2)
    (h0 : ∀ d o g, Integrable (fun y => f d o (mix (tens _ (ℝ ∙ lift T φ)) g y)) (normal _) ∧
      ∫ y, f d o (mix (tens _ (ℝ ∙ lift T φ)) g y) ∂normal _ = 0) {a : ℝ} (ha : 0 ≤ a)
    (h1 : ∀ d, ∫⁻ g, ∫⁻ y, ‖f d (total A y + lin (scale S) (S.chal d) (lift T S.key) g) g‖ₑ ^ 2 ∂normal _ ∂normal _ ≤
      ENNReal.ofReal (a ^ 2))
    (h2 : ∀ d, ∫⁻ g, ∫⁻ g', ∫⁻ y, ‖f d (total A y + lin (scale S) (S.chal d) (lift T S.key)
      (mix (tens _ (ℝ ∙ lift T φ)) g g')) g‖ₑ ^ 2 ∂normal _ ∂normal _ ∂normal _ ≤ ENNReal.ofReal (a ^ 2)) :
    |∫ p, (S.acc p.1.1 (S.hiddenOf p.1.2) (S.piecesOf p.2) : ℝ) *
      f p.1.1 (total A p.2 + lin (scale S) (S.chal p.1.1) (lift T S.key) p.1.2) p.1.2
        ∂(S.data.prod (normal _)).prod (normal _)| ≤ √(ε * S.pass.toReal) * (2 * a) := by
  obtain ⟨G, hG, herr⟩ := hk ()
  obtain ⟨i, hi⟩ := hA
  have := hS.1
  have hoff := off_mix (S := S) (T := T) hφ
  generalize (tens (Fin R × Fin n) (ℝ ∙ lift T φ)) = U at h0 h2 hoff
  have mf : ∀ {Z : Type} [MeasurableSpace Z] {d : Z → D} {z : Z → Euc (Fin R × Fin n)}
      {g : Z → Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))}, Measurable d → Measurable z → Measurable g →
      Measurable fun ω => f (d ω) (z ω) (g ω) := fun hd hz hg => by
    have := hf.comp (hd.prodMk (hz.prodMk hg))
    exact this
  let Ω := (D × (Fin T → Vec R n) × Vec R n) × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))
  let F : Ω → ℝ≥0∞ := fun ω => View.dens S A i ω.1.1 (S.hiddenOf ω.2) ω.1.2.1 ω.1.2.2
  let u : Ω → ℝ := fun ω => f ω.1.1 (view S A ω.1.2.1 ω.1.2.2) ω.2
  let σ : Ω → ℝ := fun ω => G (ω.1.1, off φ (S.hiddenOf ω.2), ω.1.2.1, ω.1.2.2)
  have mF : Measurable F :=
    meas_view hS _ i measurable_fst.fst measurable_fst.snd.fst measurable_fst.snd.snd measurable_snd
  have mu : Measurable u := mf measurable_fst.fst ((measurable_view A).comp measurable_fst.snd) measurable_snd
  have mσ : Measurable σ := hG.comp (measurable_fst.fst.prodMk (((View.measurable_off _).comp
    (S.preserving_hiddenOf.measurable.comp measurable_snd)).prodMk measurable_fst.snd))
  have hF : ∀ ω, F ω ≠ ∞ := fun ω => View.dens_ne_top hS _ _ _ _ _ _
  have inner : ∀ (k : ℝ → ℝ≥0∞), Measurable k → ∀ d g g',
      ∫⁻ p, F ((d, p), g') * k (u ((d, p), g)) ∂S.pieces.prod volume = ∫⁻ y, S.acc d (S.hiddenOf g') (S.piecesOf y) *
        k (f d (total A y + lin (scale S) (S.chal d) (lift T S.key) g') g) ∂normal _ := fun k hk d g g' =>
    view_eq hS hi d g' (k := fun z => k (f d z g)) (hk.comp (mf measurable_const measurable_id measurable_const))
  have whole : ∀ (k : ℝ → ℝ≥0∞), Measurable k →
      ∫⁻ ω, F ω * k (u ω) ∂(S.data.prod (S.pieces.prod volume)).prod (normal _) =
        ∫⁻ d, ∫⁻ g, ∫⁻ y, S.acc d (S.hiddenOf g) (S.piecesOf y) *
          k (f d (total A y + lin (scale S) (S.chal d) (lift T S.key) g) g) ∂normal _ ∂normal _ ∂S.data := fun k hk => by
    rw [lintegral_three _ _ _ (k := fun ω => F ω * k (u ω)) (mF.mul (hk.comp mu))]
    simp only [fun d g => inner k hk d g g]
  have m2 : Measurable fun t : ℝ => ‖t‖ₑ ^ 2 := measurable_enorm.pow_const 2
  have drop : ∀ d E y (t : ℝ≥0∞), S.acc d E y * t ≤ t := fun d E y t =>
    mul_le_of_le_one_left' (ENNReal.coe_le_one_iff.2 (hS.2.2.2.1 _ _ _))
  have hE : ∫⁻ ω, ‖√(F ω).toReal - √(σ ω)‖ₑ ^ 2 ∂(S.data.prod (S.pieces.prod volume)).prod (normal _) ≤
      ENNReal.ofReal (√(ε * S.pass.toReal) ^ 2) := by
    rw [sq_sqrt (by positivity), ENNReal.ofReal_mul hε.le, ENNReal.ofReal_toReal (pass_ne hS)]
    refine le_trans (le_of_eq ?_) herr
    have mE : Measurable fun q : D × (Fin M → Vec R n) × (Fin T → Vec R n) × Vec R n =>
        ‖√(View.dens S A i q.1 q.2.1 q.2.2.1 q.2.2.2).toReal - √(G (q.1, off φ q.2.1, q.2.2))‖ₑ ^ 2 :=
      m2.comp ((View.measurable_dens hS _ i).ennreal_toReal.sqrt.sub (hG.comp (measurable_fst.prodMk
        (((View.measurable_off _).comp measurable_snd.fst).prodMk measurable_snd.snd))).sqrt)
    rw [View.simError_eq hS hi, lintegral_three _ _ _ (k := fun ω => ‖√(F ω).toReal - √(σ ω)‖ₑ ^ 2)
      (m2.comp (mF.ennreal_toReal.sqrt.sub mσ.sqrt))]
    refine lintegral_congr fun d => ?_
    simp only [← enorm_hell]
    have m3 := mE.comp (measurable_prodMk_left (x := d))
    have m4 := (m3.comp (MeasurableEquiv.prodAssoc.measurable)).lintegral_prod_right' (ν := volume)
    refine (S.preserving_hiddenOf.lintegral_comp m3.lintegral_prod_right').trans ?_
    refine (lintegral_congr fun E => lintegral_prod _ (m3.comp measurable_prodMk_left).aemeasurable).trans ?_
    exact lintegral_lintegral_swap m4.aemeasurable
  have hA' : ∫⁻ ω, ‖√(F ω).toReal‖ₑ ^ 2 * ‖u ω‖ₑ ^ 2 ∂(S.data.prod (S.pieces.prod volume)).prod (normal _) ≤
      ENNReal.ofReal (a ^ 2) := by
    simp only [enorm_sqrt_sq (hF _)]
    refine (whole _ m2).trans_le ((lintegral_mono (g := fun _ => ENNReal.ofReal (a ^ 2)) fun d => le_trans
      (lintegral_mono fun g => lintegral_mono fun y => drop _ _ _ _) (h1 d)).trans (by simp))
  have hB' : ∫⁻ ω, ∫⁻ y, ‖√(F (ω.1, mix U ω.2 y)).toReal‖ₑ ^ 2 * ‖u ω‖ₑ ^ 2 ∂normal _
      ∂(S.data.prod (S.pieces.prod volume)).prod (normal _) ≤ ENNReal.ofReal (a ^ 2) := by
    simp only [enorm_sqrt_sq (hF _)]
    have m5 : Measurable fun q : Ω × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)) => F (q.1.1, mix U q.1.2 q.2) * ‖u q.1‖ₑ ^ 2 :=
      (mF.comp (preserving_resample (S.data.prod (S.pieces.prod volume)) U).measurable).mul
        (m2.comp (mu.comp measurable_fst))
    rw [lintegral_three _ _ _ m5.lintegral_prod_right']
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (a ^ 2)) fun d => le_trans (lintegral_mono fun g => ?_)
      (h2 d)).trans (by simp)
    refine (lintegral_lintegral_swap (f := fun p y => F ((d, p), mix U g y) * ‖u ((d, p), g)‖ₑ ^ 2) (m5.comp
      (((measurable_const.prodMk measurable_fst).prodMk measurable_const).prodMk measurable_snd)).aemeasurable).trans_le ?_
    exact lintegral_mono fun y => (inner _ m2 d g _).trans_le (lintegral_mono fun z => drop _ _ _ _)
  have s1 : SFinite (S.data.prod (S.pieces.prod (volume : Measure (Vec R n)))) := inferInstance
  have s2 : SFinite ((S.data.prod (S.pieces.prod (volume : Measure (Vec R n)))).prod
      (normal ((Fin M ⊕ Fin T) × (Fin R × Fin n)))) := Measure.prod.instSFinite
  have key := global ((S.data.prod (S.pieces.prod volume)).prod (normal ((Fin M ⊕ Fin T) × (Fin R × Fin n)))) (normal _)
    (τ := fun p => (p.1.1, mix U p.1.2 p.2)) (preserving_resample (S.data.prod (S.pieces.prod volume)) U)
    (fun ω y y' => by simp only [mix_mix]) (Ψ := fun ω => √(F ω).toReal) (S := fun ω => √(σ ω)) mF.ennreal_toReal.sqrt mσ.sqrt
    mu (fun ω y => by simp only [σ, hoff]) (fun ω => h0 ω.1.1 (view S A ω.1.2.1 ω.1.2.2) ω.2) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE)
  have key2 := key.trans (mul_le_mul' (half_le (sqrt_nonneg _) hE) (add_le_add (half_le ha hA') (half_le ha hB')))
  rw [← ENNReal.ofReal_add ha ha, ← ENNReal.ofReal_mul (sqrt_nonneg _), ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.norm_eq_abs, ← two_mul] at key2
  refine le_trans (le_of_eq (congrArg _ ?_)) key2
  have ma : Measurable fun p : (D × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) × Euc (Fin T × (Fin R × Fin n)) =>
      S.acc p.1.1 (S.hiddenOf p.1.2) (S.piecesOf p.2) := by
    have := hS.2.2.1.comp ((measurable_fst (α := D × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)))
      (β := Euc (Fin T × (Fin R × Fin n)))).fst.prodMk ((S.preserving_hiddenOf.measurable.comp measurable_fst.snd).prodMk
        (S.preserving_piecesOf.measurable.comp measurable_snd)))
    exact this
  have mg : Measurable fun p : (D × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) × Euc (Fin T × (Fin R × Fin n)) =>
      f p.1.1 (total A p.2 + lin (scale S) (S.chal p.1.1) (lift T S.key) p.1.2) p.1.2 :=
    mf measurable_fst.fst (((measurable_total A).comp measurable_snd).add ((measurable_lin hS _).comp measurable_fst))
      measurable_fst.snd
  refine transfer _ _ ma.coe_nnreal_real (mF.ennreal_toReal.sqrt.pow_const 2) mg mu (fun p => NNReal.coe_nonneg _)
    (fun _ => sq_nonneg _) fun k hk => ?_
  simp only [sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hF _), ENNReal.ofReal_coe_nnreal]
  have m7 := ma.coe_nnreal_ennreal.mul (hk.comp mg)
  rw [whole k hk]
  exact (lintegral_prod _ m7.aemeasurable).trans (lintegral_prod _ m7.lintegral_prod_right'.aemeasurable)

end LowerBounds.Reject.Rests.Share
