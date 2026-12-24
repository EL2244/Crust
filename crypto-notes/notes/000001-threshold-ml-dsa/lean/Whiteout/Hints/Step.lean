import Whiteout.Hints.Bridge
/-! # One exact step for an adaptive caller -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {H H' : Type} [MeasurableSpace H] [MeasurableSpace H']

noncomputable def Step.real (st : Step ι κ H H') (s : E ι) : Kernel H H' :=
  st.K ∘ₖ (Kernel.id ×ₖ
    gaussK (fun h => mv (st.C h) s) st.Γ (measurable_mv st.hC measurable_const) st.hΓ)

instance (st : Step ι κ H H') (s : E ι) : IsMarkovKernel (st.real s) := by
  unfold Step.real; infer_instance

lemma measM_Dl {C : H → Matrix κ ι ℝ} {Γ : H → Matrix κ κ ℝ} (hC : MeasM C) (hΓ : MeasM Γ) :
    MeasM fun h => Dl (C h) (Γ h) := (hC.transpose.mul hΓ.inv).mul hC

lemma Step.draw_apply (st : Step ι κ H H') (P : H → Matrix ι ι ℝ) (hP : MeasM P) (h : H) (V : E ι) :
    st.draw P hP (h, V) = Br (P h) (st.C h) (st.Γ h) V := rfl

lemma Step.measurable_dec (st : Step ι κ H H') :
    Measurable fun x : (H × E ι) × E κ => x.1.2 - aMap (st.C x.1.1) (st.Γ x.1.1) x.2 :=
  (measurable_snd.comp measurable_fst).sub
    (measurable_aMap (st.hC.comp (measurable_fst.comp measurable_fst))
      (st.hΓ.comp (measurable_fst.comp measurable_fst)) measurable_snd)

noncomputable def Step.sim (st : Step ι κ H H') (P : H → Matrix ι ι ℝ) (hP : MeasM P) :
    Kernel (H × E ι) (H' × E ι) :=
  (st.K.comap (fun x : (H × E ι) × E κ => (x.1.1, x.2)) (by fun_prop) ×ₖ
    Kernel.deterministic (fun x : (H × E ι) × E κ => x.1.2 - aMap (st.C x.1.1) (st.Γ x.1.1) x.2)
      st.measurable_dec) ∘ₖ
  (Kernel.id ×ₖ st.draw P hP)

instance (st : Step ι κ H H') (P : H → Matrix ι ι ℝ) (hP : MeasM P) :
    IsMarkovKernel (st.sim P hP) := by unfold Step.sim; infer_instance

noncomputable def post (P : H → Matrix ι ι ℝ) (hP : MeasM P) (s : E ι) : Kernel H (E ι) :=
  gaussK (fun h => mv (P h) s) P (measurable_mv hP measurable_const) hP

instance (P : H → Matrix ι ι ℝ) (hP : MeasM P) (s : E ι) : IsMarkovKernel (post P hP s) := by
  unfold post; infer_instance

lemma post_apply (P : H → Matrix ι ι ℝ) (hP : MeasM P) (s : E ι) (h : H) :
    post P hP s h = N (mv (P h) s) (P h) := rfl

lemma Step.lintegral_real (st : Step ι κ H H') (s : E ι) (h : H) {f : H' → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ h', f h' ∂(st.real s h) =
      ∫⁻ u, ∫⁻ h', f h' ∂(st.K (h, u)) ∂(N (mv (st.C h) s) (st.Γ h)) := by
  rw [Step.real, Kernel.lintegral_comp _ _ _ hf, Kernel.lintegral_id_prod hf.lintegral_kernel]
  rfl

lemma Step.real_apply (st : Step ι κ H H') (s : E ι) (h : H) :
    st.real s h = (N (mv (st.C h) s) (st.Γ h)).bind (fun u => st.K (h, u)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hK : Measurable fun u => st.K (h, u) := st.K.measurable.comp measurable_prodMk_left
  rw [st.lintegral_real s h hf, Measure.lintegral_bind hK.aemeasurable hf.aemeasurable]

lemma Step.ae_real (st : Step ι κ H H') (s : E ι) (h : H) {p : H' → Prop}
    (hp : MeasurableSet {x | p x}) (hK : ∀ u, ∀ᵐ h' ∂(st.K (h, u)), p h') :
    ∀ᵐ h' ∂(st.real s h), p h' := by
  rw [st.real_apply]
  exact Measure.ae_comp_of_ae_ae (κ := st.K.comap (fun u => (h, u)) measurable_prodMk_left) hp
    (Filter.Eventually.of_forall hK)

lemma Step.lintegral_sim (st : Step ι κ H H') (P : H → Matrix ι ι ℝ) (hP : MeasM P) (h : H)
    (V : E ι) {f : H' × E ι → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(st.sim P hP (h, V)) =
      ∫⁻ u, ∫⁻ h', f (h', V - aMap (st.C h) (st.Γ h) u) ∂(st.K (h, u))
        ∂(Br (P h) (st.C h) (st.Γ h) V) := by
  rw [Step.sim, Kernel.lintegral_comp _ _ _ hf, Kernel.lintegral_id_prod hf.lintegral_kernel,
    Step.draw_apply]
  congr 1 with u
  rw [Kernel.lintegral_prod_deterministic _ _ _ hf]
  rfl

def Step.Good (st : Step ι κ H H') (P : H → Matrix ι ι ℝ) (P' : H' → Matrix ι ι ℝ) (h : H) : Prop :=
  (P h).PosDef ∧ (st.Γ h).PosDef ∧ (P h - Dl (st.C h) (st.Γ h)).PosSemidef ∧
    ∀ u, ∀ᵐ h' ∂(st.K (h, u)), P' h' = P h - Dl (st.C h) (st.Γ h)

theorem Step.invariant (st : Step ι κ H H') {P : H → Matrix ι ι ℝ} {P' : H' → Matrix ι ι ℝ}
    (hP : MeasM P) (hP' : MeasM P') (s : E ι) (ν : Measure H) [IsProbabilityMeasure ν]
    (good : ∀ᵐ h ∂ν, st.Good P P' h) :
    st.sim P hP ∘ₘ (ν ⊗ₘ post P hP s) = (st.real s ∘ₘ ν) ⊗ₘ post P' hP' s := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hg : Measurable fun h' => ∫⁻ V, f (h', V) ∂(post P' hP' s h') :=
    hf.lintegral_kernel_prod_right'
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    Measure.lintegral_compProd hf.lintegral_kernel, Measure.lintegral_compProd hf,
    Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [good] with h ⟨g1, g2, g3, g4⟩
  let Kh : Kernel (E κ × E ι) H' := st.K.comap (fun p => (h, p.1)) (by fun_prop)
  have hF : Measurable fun p : E κ × E ι => ∫⁻ h', f (h', p.2) ∂(st.K (h, p.1)) := by
    have : Measurable fun q : (E κ × E ι) × H' => f (q.2, q.1.2) := hf.comp (by fun_prop)
    exact this.lintegral_kernel_prod_right' (κ := Kh)
  have hm : Measurable (fun p : E ι × E κ => (p.2, p.1 - aMap (st.C h) (st.Γ h) p.2)) := by
    unfold aMap; fun_prop
  have B := congrArg (fun μ => ∫⁻ p, ∫⁻ h', f (h', p.2) ∂(st.K (h, p.1)) ∂μ)
    (bridge (st.C h) g1 g2 g3 s)
  rw [lintegral_map hF hm, lintegral_prod _ hF.aemeasurable] at B
  have B2 := Measure.lintegral_compProd (μ := N (mv (P h) s) (P h))
    (κ := Br (P h) (st.C h) (st.Γ h)) (hF.comp hm)
  simp_rw [st.lintegral_sim P hP h _ hf]
  rw [post_apply, st.lintegral_real s h hg]
  refine (B2.symm.trans B).trans ?_
  congr 1 with u
  dsimp only
  rw [lintegral_lintegral_swap (f := fun V h' => f (h', V))
    (hf.comp measurable_swap).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [g4 u] with h' e
  rw [post_apply, e]

noncomputable def realLaw (st : ℕ → Step ι κ H H) (s : E ι) (ν : Measure H) : ℕ → Measure H
  | 0 => ν
  | n + 1 => (st n).real s ∘ₘ realLaw st s ν n

noncomputable def simLaw (st : ℕ → Step ι κ H H) (P : ℕ → H → Matrix ι ι ℝ)
    (hP : ∀ n, MeasM (P n)) (ν₀ : Measure (H × E ι)) : ℕ → Measure (H × E ι)
  | 0 => ν₀
  | n + 1 => (st n).sim (P n) (hP n) ∘ₘ simLaw st P hP ν₀ n

instance realLaw_prob (st : ℕ → Step ι κ H H) (s : E ι) (ν : Measure H) [IsProbabilityMeasure ν]
    (n : ℕ) : IsProbabilityMeasure (realLaw st s ν n) := by
  induction n with
  | zero => unfold realLaw; infer_instance
  | succ n ih => unfold realLaw; infer_instance

theorem machine_invariant (st : ℕ → Step ι κ H H) (P : ℕ → H → Matrix ι ι ℝ)
    (hP : ∀ n, MeasM (P n)) (s : E ι) (ν : Measure H) [IsProbabilityMeasure ν]
    (good : ∀ n, ∀ᵐ h ∂(realLaw st s ν n), (st n).Good (P n) (P (n + 1)) h) (n : ℕ) :
    simLaw st P hP (ν ⊗ₘ post (P 0) (hP 0) s) n = realLaw st s ν n ⊗ₘ post (P n) (hP n) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [simLaw, ih, realLaw]
    exact (st n).invariant (hP n) (hP (n + 1)) s _ (good n)

end AdaptiveHints.Proof
