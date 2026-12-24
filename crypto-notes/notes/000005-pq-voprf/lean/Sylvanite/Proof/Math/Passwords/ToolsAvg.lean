import Sylvanite.Proof.Math.Passwords.ToolsDefs
import Sylvanite.Proof.Math.Oracle.Sim
/-!
The lazily sampled oracle is an average over fixed functions; renaming of queries, and left queries answered by a
fixed function.
-/
open ENNReal MeasureTheory
namespace Sylvanite.Pw
open Sylvanite.Comp
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section Avg
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {α : Type}

/-- A uniform function. -/
noncomputable def fnLaw (R : Q → Type) [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] :
    @Measure (∀ q, R q) (@MeasurableSpace.pi _ R fun _ => ⊤) :=
  letI : ∀ q, MeasurableSpace (R q) := fun _ => ⊤
  Measure.infinitePi fun q => (unif R q).toMeasure

instance : IsProbabilityMeasure (fnLaw R) := by
  letI : ∀ q, MeasurableSpace (R q) := fun _ => ⊤
  unfold fnLaw; infer_instance

theorem meas_ex {Ω β : Type} {_ : MeasurableSpace Ω} (p : PMF β) {f : β → Ω → ℝ≥0∞}
    (hf : ∀ b, Measurable (f b)) : Measurable fun ω => Ex p fun b => f b ω := by
  have hc := p.support_countable.to_subtype
  have : (fun ω => Ex p fun b => f b ω) = fun ω => ∑' b : p.support, p b * f b ω := by
    funext ω
    exact (tsum_subtype_eq_of_support_subset (f := fun b => p b * f b ω) fun b hb => by
      intro h; exact hb (by simp [h])).symm
  rw [this]
  exact Measurable.tsum fun b => (hf b).const_mul _

theorem lint_ex {Ω β : Type} {_ : MeasurableSpace Ω} (μ : Measure Ω) (p : PMF β) {f : β → Ω → ℝ≥0∞}
    (hf : ∀ b, Measurable (f b)) : ∫⁻ ω, (Ex p fun b => f b ω) ∂μ = Ex p fun b => ∫⁻ ω, f b ω ∂μ := by
  have hc := p.support_countable.to_subtype
  have e : ∀ g : β → ℝ≥0∞, Ex p g = ∑' b : p.support, p b * g b := fun g =>
    (tsum_subtype_eq_of_support_subset (f := fun b => p b * g b) fun b hb => by
      intro h; exact hb (by simp [h])).symm
  simp only [e]
  rw [lintegral_tsum fun b : p.support => ((hf b).const_mul _).aemeasurable]
  exact tsum_congr fun b => lintegral_const_mul _ (hf b)

theorem meas_eval (c : Comp Q R α) (f : α → ℝ≥0∞) :
    @Measurable _ _ (@MeasurableSpace.pi _ R fun _ => ⊤) _ fun H => Ex (c.eval H) f := by
  letI : ∀ q, MeasurableSpace (R q) := fun _ => ⊤
  induction c with
  | pure a => simp only [Comp.eval]; exact measurable_const
  | sample p k ih => simp only [Comp.eval, ex_bind]; exact meas_ex p ih
  | query q k ih =>
    classical
    have : (fun H : ∀ q, R q => Ex ((Comp.query q k).eval H) f) =
        fun H => ∑ r, if H q = r then Ex ((k r).eval H) f else 0 := by
      funext H; simp [Comp.eval]
    rw [this]
    refine Finset.measurable_sum _ fun r _ => Measurable.ite ?_ (ih r) measurable_const
    exact measurable_pi_apply q (MeasurableSet.of_discrete (s := {r}))

theorem meas_update (q : Q) (r : R q) :
    @Measurable _ _ (@MeasurableSpace.pi _ R fun _ => ⊤) (@MeasurableSpace.pi _ R fun _ => ⊤) fun H => Function.update H q r := by
  letI : ∀ q, MeasurableSpace (R q) := fun _ => ⊤
  exact measurable_update_left

theorem meas_overlay (L : Log Q R) : @Measurable _ _ (@MeasurableSpace.pi _ R fun _ => ⊤) (@MeasurableSpace.pi _ R fun _ => ⊤) L.overlay := by
  letI : ∀ q, MeasurableSpace (R q) := fun _ => ⊤
  refine Measurable.of_eval fun q => ?_
  unfold Log.overlay
  cases L.get q with
  | none => exact measurable_pi_apply q
  | some r => exact measurable_const

/-- Drawing one value again keeps the law. -/
theorem lint_update (q : Q) {g : (∀ q, R q) → ℝ≥0∞} (hg : @Measurable _ _ (@MeasurableSpace.pi _ R fun _ => ⊤) _ g) :
    ∫⁻ H, g H ∂fnLaw R = Ex (unif R q) fun r => ∫⁻ H, g (Function.update H q r) ∂fnLaw R := by
  letI : ∀ q, MeasurableSpace (R q) := fun _ => ⊤
  classical
  have h : (∑ r, unif R q r • (fnLaw R).map fun H => Function.update H q r) = fnLaw R := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    have hm : MeasurableSet (Set.pi (↑s) t) := MeasurableSet.pi s.countable_toSet fun i _ => ht i
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (meas_update q _) hm]
    have e : ∀ r, (fun H => Function.update H q r) ⁻¹' Set.pi (↑s) t =
        if q ∈ s → r ∈ t q then Set.pi (↑(s.erase q)) t else ∅ := fun r => by
      ext H
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
      split_ifs with h
      · simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_erase]
        refine ⟨fun a i hi => by simpa [Function.update_of_ne hi.1] using a i hi.2, fun a i hi => ?_⟩
        by_cases e : i = q
        · subst e; simpa using h hi
        · simpa [Function.update_of_ne e] using a i ⟨e, hi⟩
      · simp only [Set.mem_empty_iff_false, iff_false]
        exact fun a => h fun hq => by simpa using a q hq
    have e2 : fnLaw R (Set.pi (↑(s.erase q)) t) = ∏ i ∈ s.erase q, (unif R i).toMeasure (t i) :=
      Measure.infinitePi_pi _ fun i _ => ht i
    simp only [e, apply_ite (fnLaw R), e2, measure_empty, mul_ite, mul_zero]
    by_cases hq : q ∈ s
    · rw [← Finset.mul_prod_erase s _ hq, PMF.toMeasure_apply_fintype, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ t q <;> simp [hq, hr, Set.indicator]
    · simp only [hq, false_imp_iff, if_true, ← Finset.sum_mul, Finset.erase_eq_of_notMem hq]
      rw [← tsum_fintype (L := .unconditional _), PMF.tsum_coe, one_mul]
  conv_lhs => rw [← h]
  rw [lintegral_finsetSum_measure, Ex, tsum_fintype]
  exact Finset.sum_congr rfl fun r _ => by
    rw [lintegral_smul_measure, lintegral_map hg (meas_update q r), smul_eq_mul]

theorem ex_out_overlay (c : Comp Q R α) (f : α → ℝ≥0∞) (L : Log Q R) :
    Ex (out (unif R) c L) f = ∫⁻ H, Ex (c.eval (L.overlay H)) f ∂fnLaw R := by
  induction c generalizing L with
  | pure a => simp [Comp.eval, ex_pure]
  | sample p k ih =>
    simp only [out_sample, Comp.eval, ex_bind, ih]
    exact (lint_ex _ p fun b => (meas_eval (k b) f).comp (meas_overlay L)).symm
  | query q k ih =>
    rw [out_query, ex_bind]
    cases h : L.get q with
    | some r =>
      rw [ro_of_some _ h, ex_pure, ih]
      simp [Comp.eval, Log.overlay, h]
    | none =>
      rw [ro_of_none _ h, ex_map,
        lint_update q (g := fun H => Ex ((Comp.query q k).eval (L.overlay H)) f)
          ((meas_eval (.query q k) f).comp (meas_overlay L))]
      refine ex_congr _ fun r _ => ?_
      rw [ih]
      refine lintegral_congr fun H => ?_
      simp only [Comp.eval, Log.overlay_cons h]
      simp [Log.overlay, h]

theorem meas_pr_eval (c : Comp Q R α) (E : α → Prop) :
    @Measurable _ _ (@MeasurableSpace.pi _ R fun _ => ⊤) _ fun H => Pr (c.eval H) E := by
  simp only [pr_eq_ex]; exact meas_eval c _

theorem pr_out (c : Comp Q R α) (E : α → Prop) :
    Pr (out (unif R) c []) E = ∫⁻ H, Pr (c.eval H) E ∂fnLaw R := by
  simp only [pr_eq_ex]; exact ex_out_overlay c _ []

theorem out_transfer {ι : Type} (s : Finset ι) {A : ι → Type} {c : Comp Q R α} {E : α → Prop}
    {d : ∀ i, Comp Q R (A i)} {F : ∀ i, A i → Prop} {ε : ℝ≥0∞}
    (h : ∀ H, Pr (c.eval H) E ≤ ∑ i ∈ s, Pr ((d i).eval H) (F i) + ε) :
    Pr (out (unif R) c []) E ≤ ∑ i ∈ s, Pr (out (unif R) (d i) []) (F i) + ε := by
  simp only [pr_out]
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_finsetSum _ fun i _ => meas_pr_eval _ _]
  simp

theorem out_congr_eval {c c' : Comp Q R α} (h : ∀ H, c.eval H = c'.eval H) :
    out (unif R) c [] = out (unif R) c' [] :=
  close_zero fun E => by simp [pr_out, h]

variable {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]

/-- Queries may be renamed, and their answers computed from larger uniform ones. -/
theorem out_reindex {ι : Q → Q'} (hι : Function.Injective ι) (g : ∀ q, R' (ι q) → R q)
    (hg : ∀ q, (unif R' (ι q)).map (g q) = unif R q) (c : Comp Q R α) :
    out (unif R') (c.subst fun q => g q <$> Comp.ask (ι q)) [] = out (unif R) c [] := by
  rw [out, run_subst]
  refine run_fst_eq (fun L' L => ∀ q, L.get q = (L'.get (ι q)).map (g q)) (fun q L' L h => ?_) c
    (fun _ => rfl)
  have e : (g q <$> Comp.ask (ι q) : Comp Q' R' _).run (ro (unif R')) L' =
      (ro (unif R') (ι q) L').map fun o => (g q o.1, o.2) := by simp
  rw [e]
  cases e' : L'.get (ι q) with
  | some r =>
    rw [ro_of_some _ e', ro_of_some _ ((h q).trans (by rw [e']; rfl)), PMF.pure_map]
    exact .pure ⟨rfl, h⟩
  | none =>
    rw [ro_of_none _ e', ro_of_none _ ((h q).trans (by rw [e']; rfl)), ← hg, PMF.map_comp, PMF.map_comp]
    refine .of_map _ _ _ fun r _ => ⟨rfl, fun q' => ?_⟩
    by_cases e : q' = q
    · subst e; simp
    · simp only [Function.comp]
      rw [Log.get_cons_ne e, Log.get_cons_ne (hι.ne e), h]

theorem out_keepL (c : Comp (Q ⊕ Q') (SumR R R') α) :
    out (unif R) (Prod.fst <$> c.sim (keepL (ro (unif R'))) []) [] = out (unif (SumR R R')) c [] := by
  have := congrArg (PMF.map Prod.fst) (run_ro_split (unif (SumR R R')) c [])
  rw [PMF.map_comp] at this
  refine Eq.trans ?_ this.symm
  simp only [out, run_map, run_keepL, PMF.map_comp]
  rfl

/-- The left queries are answered by `F`. -/
def fixC (F : ∀ q, R q) : ∀ q : Q ⊕ Q', Comp Q' R' (SumR R R' q)
  | .inl q => .pure (F q)
  | .inr q => Comp.ask q

theorem eval_keepL (c : Comp (Q ⊕ Q') (SumR R R') α) (F : ∀ q, R q) :
    (Prod.fst <$> c.sim (keepL (ro (unif R'))) []).eval F = out (unif R') (c.subst (fixC F)) [] := by
  rw [out, run_subst, eval_map, eval_sim]
  congr 2; funext q L
  rcases q with q | q <;> simp [keepL, fixC, PMF.pure_map]

theorem pr_out_fix (c : Comp (Q ⊕ Q') (SumR R R') α) (E : α → Prop) :
    Pr (out (unif (SumR R R')) c []) E = ∫⁻ F, Pr (out (unif R') (c.subst (fixC F)) []) E ∂fnLaw R := by
  simp only [← out_keepL, pr_out (R := R), eval_keepL]

theorem meas_out_fix (c : Comp (Q ⊕ Q') (SumR R R') α) (E : α → Prop) :
    @Measurable _ _ (@MeasurableSpace.pi _ R fun _ => ⊤) _ fun F => Pr (out (unif R') (c.subst (fixC F)) []) E := by
  simp only [← eval_keepL]; exact meas_pr_eval _ _

theorem out_eager [Fintype Q] (c : Comp (Q ⊕ Q') (SumR R R') α) : out (unif (SumR R R')) c [] =
    (PMF.uniformOfFintype (∀ q, R q)).bind fun F => out (unif R') (c.subst (fixC F)) [] := by
  rw [← out_keepL, out, lazy_eq_eager_unif]
  congr 1; funext F; exact eval_keepL c F
end Avg
end Sylvanite.Pw
