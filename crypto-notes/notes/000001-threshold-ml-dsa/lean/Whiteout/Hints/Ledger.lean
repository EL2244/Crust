import Whiteout.Hints.Measurable
import Whiteout.Hints.Rounding
import Whiteout.Hints.Step
/-! # A ledger of hints -/

section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {X : Type} [MeasurableSpace X]

structure Move (ι κ X : Type) [Fintype κ] [MeasurableSpace X] where
  C : X → Matrix κ ι ℝ
  Γ : X → Matrix κ κ ℝ
  hC : MeasM C
  hΓ : MeasM Γ
  out : Kernel (X × E κ) X
  refuse : Kernel X X
  markov_out : IsMarkovKernel out
  markov_refuse : IsMarkovKernel refuse
instance (mo : Move ι κ X) : IsMarkovKernel mo.out := mo.markov_out
instance (mo : Move ι κ X) : IsMarkovKernel mo.refuse := mo.markov_refuse
abbrev St (ι X : Type) := X × (ι → ι → ℝ)
def Tm (h : St ι X) : Matrix ι ι ℝ := Matrix.of h.2

lemma measM_Tm : MeasM (Tm : St ι X → Matrix ι ι ℝ) := fun i j =>
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)

def Move.Ok (mo : Move ι κ X) (Bud : Matrix ι ι ℝ) (h : St ι X) : Prop :=
  (mo.Γ h.1).PosDef ∧ (Bud - (Tm h + Dl (mo.C h.1) (mo.Γ h.1))).PosSemidef

lemma Move.measM_next (mo : Move ι κ X) :
    MeasM fun h : St ι X => Tm h + Dl (mo.C h.1) (mo.Γ h.1) :=
  measM_Tm.add ((measM_Dl mo.hC mo.hΓ).comp measurable_fst)

lemma Move.measurableSet_ok (mo : Move ι κ X) (Bud : Matrix ι ι ℝ) :
    MeasurableSet {h : St ι X | mo.Ok Bud h} :=
  (measurableSet_posDef (mo.hΓ.comp measurable_fst)).inter
    (measurableSet_posSemidef ((MeasM.const Bud).sub mo.measM_next))

noncomputable def Move.update (mo : Move ι κ X) (Bud : Matrix ι ι ℝ) :
    Kernel (St ι X × E κ) (St ι X) :=
  Kernel.piecewise (s := {p | mo.Ok Bud p.1}) (measurable_fst (mo.measurableSet_ok Bud))
    (mo.out.comap (fun p : St ι X × E κ => (p.1.1, p.2)) (by fun_prop) ×ₖ
      Kernel.deterministic
        (fun p : St ι X × E κ => fun i j => (Tm p.1 + Dl (mo.C p.1.1) (mo.Γ p.1.1)) i j)
        (mo.measM_next.comp measurable_fst).measurable_pi)
    (mo.refuse.comap (fun p : St ι X × E κ => p.1.1) (by fun_prop) ×ₖ
      Kernel.deterministic (fun p : St ι X × E κ => p.1.2) (by fun_prop))

instance (mo : Move ι κ X) (Bud : Matrix ι ι ℝ) : IsMarkovKernel (mo.update Bud) := by
  unfold Move.update; infer_instance

lemma Move.update_ok (mo : Move ι κ X) {Bud : Matrix ι ι ℝ} {h : St ι X} (hok : mo.Ok Bud h)
    (u : E κ) : mo.update Bud (h, u) = (mo.out (h.1, u)).map
      (fun x => (x, fun i j => (Tm h + Dl (mo.C h.1) (mo.Γ h.1)) i j)) := by
  rw [Move.update, Kernel.piecewise_apply, if_pos (by exact hok), Kernel.prod_apply,
    Kernel.deterministic_apply, Measure.prod_dirac]
  rfl

lemma Move.update_refused (mo : Move ι κ X) {Bud : Matrix ι ι ℝ} {h : St ι X} (hok : ¬ mo.Ok Bud h)
    (u : E κ) : mo.update Bud (h, u) = (mo.refuse h.1).map (fun x => (x, h.2)) := by
  rw [Move.update, Kernel.piecewise_apply, if_neg (by exact hok), Kernel.prod_apply,
    Kernel.deterministic_apply, Measure.prod_dirac]
  rfl

noncomputable def Move.step (mo : Move ι κ X) (Bud : Matrix ι ι ℝ) : Step ι κ (St ι X) (St ι X) where
  C h := if mo.Ok Bud h then mo.C h.1 else 0
  Γ h := if mo.Ok Bud h then mo.Γ h.1 else 1
  hC := MeasM.ite (mo.measurableSet_ok Bud) (mo.hC.comp measurable_fst) (MeasM.const 0)
  hΓ := MeasM.ite (mo.measurableSet_ok Bud) (mo.hΓ.comp measurable_fst) (MeasM.const 1)
  K := mo.update Bud
  markov := inferInstance

theorem Move.real_ok (mo : Move ι κ X) {Bud : Matrix ι ι ℝ} {h : St ι X} (hok : mo.Ok Bud h)
    (s : E ι) : (mo.step Bud).real s h = (N (mv (mo.C h.1) s) (mo.Γ h.1)).bind
      (fun u => (mo.out (h.1, u)).map
        (fun x => (x, fun i j => (Tm h + Dl (mo.C h.1) (mo.Γ h.1)) i j))) := by
  rw [Step.real_apply]
  simp only [Move.step, if_pos hok, mo.update_ok hok]

theorem Move.real_refused (mo : Move ι κ X) {Bud : Matrix ι ι ℝ} {h : St ι X} (hok : ¬ mo.Ok Bud h)
    (s : E ι) : (mo.step Bud).real s h = (mo.refuse h.1).map (fun x => (x, h.2)) := by
  rw [Step.real_apply]
  simp only [Move.step, mo.update_refused hok]
  rw [Measure.bind_const]; simp

lemma ae_snd_map (μ : Measure X) (T : ι → ι → ℝ) :
    ∀ᵐ h' ∂(μ.map (fun x => ((x, T) : St ι X))), h'.2 = T := by
  have hm : MeasurableSet {h' : St ι X | h'.2 = T} := measurable_snd (measurableSet_singleton T)
  exact (ae_map_iff (by fun_prop) hm).2 (Filter.Eventually.of_forall fun _ => rfl)

lemma Move.ae_ledger (mo : Move ι κ X) (Bud : Matrix ι ι ℝ) (h : St ι X) (u : E κ) :
    ∀ᵐ h' ∂(mo.update Bud (h, u)),
      Tm h' = Tm h + Dl ((mo.step Bud).C h) ((mo.step Bud).Γ h) := by
  by_cases hok : mo.Ok Bud h
  · rw [mo.update_ok hok]
    filter_upwards [ae_snd_map (mo.out (h.1, u)) _] with h' e
    simp only [Move.step, if_pos hok]
    rw [Tm, e]; rfl
  · rw [mo.update_refused hok]
    filter_upwards [ae_snd_map (mo.refuse h.1) h.2] with h' e
    simp only [Move.step, if_neg hok, Dl, Matrix.mul_zero, add_zero]
    rw [Tm, e]; rfl
noncomputable def init (ι : Type) (ν : Measure X) : Measure (St ι X) := ν.map fun x => (x, 0)

instance (ν : Measure X) [IsProbabilityMeasure ν] : IsProbabilityMeasure (init ι ν) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

noncomputable def realRun (mo : ℕ → Move ι κ X) (Bud : Matrix ι ι ℝ) (s : E ι) (ν : Measure X)
    (n : ℕ) : Measure (St ι X) := realLaw (fun n => (mo n).step Bud) s (init ι ν) n

instance (mo : ℕ → Move ι κ X) (Bud : Matrix ι ι ℝ) (s : E ι) (ν : Measure X)
    [IsProbabilityMeasure ν] (n : ℕ) : IsProbabilityMeasure (realRun mo Bud s ν n) := by
  unfold realRun; infer_instance

theorem ledger_bounds (mo : ℕ → Move ι κ X) {Bud : Matrix ι ι ℝ} (hB : Bud.PosSemidef) (s : E ι)
    (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ) :
    ∀ᵐ h ∂(realRun mo Bud s ν n), (Tm h).PosSemidef ∧ (Bud - Tm h).PosSemidef := by
  have hm : MeasurableSet {h : St ι X | (Tm h).PosSemidef ∧ (Bud - Tm h).PosSemidef} :=
    (measurableSet_posSemidef measM_Tm).inter
      (measurableSet_posSemidef ((MeasM.const Bud).sub measM_Tm))
  induction n with
  | zero =>
    filter_upwards [ae_snd_map ν (0 : ι → ι → ℝ)] with h e
    have : Tm h = 0 := by rw [Tm, e]; rfl
    rw [this]; exact ⟨PosSemidef.zero, by simpa using hB⟩
  | succ n ih =>
    refine Measure.ae_comp_of_ae_ae hm ?_
    filter_upwards [ih] with h ⟨i1, i2⟩
    by_cases hok : (mo n).Ok Bud h
    · refine Step.ae_real _ s h hm fun u => ?_
      filter_upwards [(mo n).ae_ledger Bud h u] with h' e
      simp only [Move.step, if_pos hok] at e
      rw [e]; exact ⟨i1.add (delta_psd _ hok.1), hok.2⟩
    · rw [(mo n).real_refused hok]
      filter_upwards [ae_snd_map ((mo n).refuse h.1) h.2] with h' e
      have : Tm h' = Tm h := by rw [Tm, e]; rfl
      rw [this]; exact ⟨i1, i2⟩
def remaining (P₀ : Matrix ι ι ℝ) (h : St ι X) : Matrix ι ι ℝ := P₀ - Tm h

lemma measM_remaining (P₀ : Matrix ι ι ℝ) : MeasM (remaining P₀ : St ι X → _) :=
  (MeasM.const P₀).sub measM_Tm

noncomputable def simRun (mo : ℕ → Move ι κ X) (Bud P₀ : Matrix ι ι ℝ) :
    ℕ → Kernel (St ι X × E ι) (St ι X × E ι)
  | 0 => Kernel.id
  | n + 1 => ((mo n).step Bud).sim (remaining P₀) (measM_remaining P₀) ∘ₖ simRun mo Bud P₀ n

instance simRun_markov (mo : ℕ → Move ι κ X) (Bud P₀ : Matrix ι ι ℝ) (n : ℕ) :
    IsMarkovKernel (simRun mo Bud P₀ n) := by
  induction n with
  | zero => unfold simRun; infer_instance
  | succ n ih => unfold simRun; infer_instance

lemma simRun_comp (mo : ℕ → Move ι κ X) (Bud P₀ : Matrix ι ι ℝ) (ν₀ : Measure (St ι X × E ι))
    (n : ℕ) : simRun mo Bud P₀ n ∘ₘ ν₀ = simLaw (fun n => (mo n).step Bud)
      (fun _ => remaining P₀) (fun _ => measM_remaining P₀) ν₀ n := by
  induction n with
  | zero => simp [simRun, simLaw]
  | succ n ih => rw [simRun, simLaw, ← ih, Measure.comp_assoc]

theorem hint_machine (mo : ℕ → Move ι κ X) {Bud P₀ : Matrix ι ι ℝ} (hB : Bud.PosSemidef)
    (hgap : (P₀ - Bud).PosDef) (s : E ι) (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ) :
    simRun mo Bud P₀ n ∘ₘ ((init ι ν).prod (N (mv P₀ s) P₀)) =
      realRun mo Bud s ν n ⊗ₘ post (remaining P₀) (measM_remaining P₀) s := by
  have h0 : (init ι ν).prod (N (mv P₀ s) P₀) =
      init ι ν ⊗ₘ post (remaining P₀) (measM_remaining P₀) s := by
    rw [← Measure.compProd_const]
    refine Measure.compProd_congr ?_
    filter_upwards [ae_snd_map ν (0 : ι → ι → ℝ)] with h e
    have : remaining P₀ h = P₀ := by
      have : Tm h = 0 := by rw [Tm, e]; rfl
      rw [remaining, this, sub_zero]
    rw [post_apply, this, Kernel.const_apply]
  rw [simRun_comp, h0]
  refine machine_invariant (fun n => (mo n).step Bud) (fun _ => remaining P₀)
    (fun _ => measM_remaining P₀) s (init ι ν) (fun n => ?_) n
  filter_upwards [ledger_bounds mo hB s ν n] with h ⟨_, i2⟩
  have hP : (remaining P₀ h).PosDef := by
    have : remaining P₀ h = (P₀ - Bud) + (Bud - Tm h) := by rw [remaining]; abel
    rw [this]; exact hgap.add_posSemidef i2
  refine ⟨hP, ?_, ?_, fun u => ?_⟩
  · by_cases hok : (mo n).Ok Bud h
    · simpa only [Move.step, if_pos hok] using hok.1
    · simpa only [Move.step, if_neg hok] using PosDef.one
  · by_cases hok : (mo n).Ok Bud h
    · simp only [Move.step, if_pos hok]
      have : remaining P₀ h - Dl ((mo n).C h.1) ((mo n).Γ h.1) =
          (P₀ - Bud) + (Bud - (Tm h + Dl ((mo n).C h.1) ((mo n).Γ h.1))) := by
        rw [remaining]; abel
      rw [this]; exact hgap.posSemidef.add hok.2
    · simpa only [Move.step, if_neg hok, Dl, Matrix.mul_zero, sub_zero] using hP.posSemidef
  · filter_upwards [(mo n).ae_ledger Bud h u] with h' e
    rw [remaining, remaining, e]; abel

end AdaptiveHints.Proof
end

section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma measurable_D₂ {H : Type} [MeasurableSpace H] {s μ : H → κ → ℝ} (hs : Measurable s)
    (hμ : Measurable μ) : Measurable fun h => D (s h) (μ h) := by
  have hd : ∀ (i : κ) (j : ℤ), Measurable fun h => dpm (s h i) (μ h i) j := fun i j => by
    have h1 : Measurable fun h => s h i := (measurable_pi_apply i).comp hs
    have h2 : Measurable fun h => μ h i := (measurable_pi_apply i).comp hμ
    unfold dpm theta rho
    exact Measurable.div (by fun_prop) (Measurable.tsum fun j => by fun_prop)
  refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
  simp_rw [← Measure.tsum_indicator_apply_singleton _ t ht]
  refine Measurable.tsum fun z => ?_
  by_cases hz : z ∈ t
  · simp only [Set.indicator_of_mem hz, D_singleton]
    exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => hd i _)
  · simp only [Set.indicator_of_notMem hz]; exact measurable_const

variable {α : ℝ}

lemma lintegral_N_shift {S T : Matrix κ κ ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) (μ o : E κ)
    {g : E κ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, ∫⁻ v, g v ∂(N (u + o) T) ∂(N μ S) = ∫⁻ v, g v ∂(N (μ + o) (S + T)) := by
  have h := gauss_sum_map (μ₁ := μ) (μ₂ := o) hS hT (1 : Matrix κ κ ℝ) (1 : Matrix κ κ ℝ)
  simp only [mv_one, transpose_one, Matrix.one_mul, Matrix.mul_one] at h
  rw [← h, lintegral_map hg (by fun_prop), lintegral_prod _ (by fun_prop)]
  congr 1 with u
  rw [← N_map_add, lintegral_map hg (by fun_prop)]

noncomputable def er0 (α : ℝ) (κ : Type) [Fintype κ] : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (r0 α (Fintype.card κ)))

lemma one_le_er0 (hα : 1 ≤ α) : 1 ≤ er0 α κ := by
  rw [er0, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (r0_nonneg hα _))

lemma er0_pow (n : ℕ) :
    er0 α κ ^ n = ENNReal.ofReal (Real.exp (n * r0 α (Fintype.card κ))) := by
  rw [er0, ← ENNReal.ofReal_pow (Real.exp_pos _).le, Real.exp_nat_mul]

end AdaptiveHints.Proof
end
