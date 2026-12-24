import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Stewart
-- A copy of `Glaze.Centred.Game.Proof.Heavy.Unwind` at the constants of ML-DSA-87.
/-! # The coins of a product of factors, given the image of one vector -/
noncomputable section
namespace Glaze.Game.Heavy.Unwind
open MeasureTheory ProbabilityTheory Pingo.Scores.Twist
open scoped RealInnerProductSpace
variable {n : ℕ} {X : Type} [MeasurableSpace X]

theorem measurable_inverse {F : X → Vec n ≃ₗᵢ[ℝ] Vec n} (h : Measurable fun p : X × Vec n => F p.1 p.2) :
    Measurable fun p : X × Vec n => (F p.1).symm p.2 := by
  have e : (fun p : X × Vec n => (F p.1).symm p.2) = fun p => ∑ i, ⟪F p.1 (axis i), p.2⟫ • axis i := funext fun p => by
    have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' ((F p.1).symm p.2)
    simp only [EuclideanSpace.basisFun_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (F p.1).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rw [e]
  refine Finset.measurable_sum _ fun i _ => Measurable.smul_const (Measurable.inner ?_ measurable_snd) _
  exact h.comp (f := fun p : X × Vec n => (p.1, axis i)) (by fun_prop)

theorem place_eq {t : ℕ} {Q : Vec n ≃ₗᵢ[ℝ] Vec n} (h : Fixes t Q) (y : Vec n) {i : Fin n} (hi : i.val < t) : Q y i = y i := by
  have := Q.inner_map_map (axis i) y
  rw [h i hi, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at this
  simpa using this

theorem foldr_keeps {ι : Type} {t : ℕ} {Q : ι → Vec n ≃ₗᵢ[ℝ] Vec n} (h : ∀ s, Fixes t (Q s)) (a : Vec n) : ∀ l : List ι,
    ‖l.foldr (fun s y => Q s y) a‖ = ‖a‖ ∧ ∀ i : Fin n, i.val < t → l.foldr (fun s y => Q s y) a i = a i
  | [] => ⟨rfl, fun _ _ => rfl⟩
  | s :: l => ⟨((Q s).norm_map _).trans (foldr_keeps h a l).1, fun i hi => (place_eq (h s) _ hi).trans ((foldr_keeps h a l).2 i hi)⟩

theorem measurableSet_keeps (a : Vec n) (t : Fin n) : MeasurableSet {y : Vec n | ‖y‖ = ‖a‖ ∧ ∀ i ≤ t, y i = a i} :=
  measurableSet_setOfPred.2 ((measurable_norm.eq measurable_const).and (.forall fun i => measurable_const.imp (Measurable.eq (by fun_prop) measurable_const)))

/-- `A` turns a fresh coin into the coin of factor `t`, given the image under this factor. -/
structure Aim (a : Vec n) (t : Fin n) (ξ : Measure X) (F : X → Vec n ≃ₗᵢ[ℝ] Vec n) (A : Vec n → X → X) : Prop where
  step : Step t ξ F
  meas : Measurable fun p : Vec n × X => A p.1 p.2
  law : ∀ (ν : Measure (Vec n)) [IsProbabilityMeasure ν], Invariant (t + 1) ν → (∀ᵐ y ∂ν, ‖y‖ = ‖a‖ ∧ ∀ i ≤ t, y i = a i) →
    (((ξ.prod ν).map fun p => F p.1 p.2).prod ξ).map (fun p => (A p.1 p.2, p.1)) = (ξ.prod ν).map fun p => (p.1, F p.1 p.2)

/-- Each coin is turned, and its factor is then removed. -/
def back : ∀ (k : ℕ) (_ : Fin k → X → Vec n ≃ₗᵢ[ℝ] Vec n) (_ : Fin k → Vec n → X → X), Vec n → (Fin k → X) → Fin k → X
  | 0, _, _, _, g => g
  | k + 1, F, A, z, g => Fin.cons (A 0 z (g 0))
      (back k (fun s => F s.succ) (fun s => A s.succ) ((F 0 (A 0 z (g 0))).symm z) fun s => g s.succ)

omit [MeasurableSpace X] in
theorem back_eq : ∀ (k : ℕ) (F : Fin k → X → Vec n ≃ₗᵢ[ℝ] Vec n) (A : Fin k → Vec n → X → X) (z : Vec n) (g y : Fin k → X)
    (P : ℕ → Vec n → Prop), P 0 z → (∀ (s : Fin k) w, P s w → A s w (g s) = y s ∧ P (s + 1) ((F s (y s)).symm w)) → back k F A z g = y
  | 0, _, _, _, _, _, _, _, _ => Subsingleton.elim _ _
  | k + 1, F, A, z, g, y, P, h0, h => by
    obtain ⟨e, p⟩ := h 0 z h0
    rw [back, e, back_eq k _ _ _ _ (fun s => y s.succ) (fun m => P (m + 1)) p fun s => h s.succ]
    exact Fin.cons_self_tail y

theorem measurable_finCons_pair {k : ℕ} : Measurable fun p : X × (Fin k → X) => (Fin.cons p.1 p.2 : Fin (k + 1) → X) :=
  Measurable.of_eval fun s => Fin.cases measurable_fst (fun s => (measurable_pi_apply s).comp measurable_snd) s

theorem measurable_back : ∀ (k : ℕ) (F : Fin k → X → Vec n ≃ₗᵢ[ℝ] Vec n) (A : Fin k → Vec n → X → X),
    (∀ s, Measurable fun p : X × Vec n => F s p.1 p.2) → (∀ s, Measurable fun p : Vec n × X => A s p.1 p.2) →
    Measurable fun p : Vec n × (Fin k → X) => back k F A p.1 p.2
  | 0, _, _, _, _ => measurable_snd
  | k + 1, F, A, hF, hA => by
    have m0 : Measurable fun p : Vec n × (Fin (k + 1) → X) => A 0 p.1 (p.2 0) :=
      (hA 0).comp (f := fun p : Vec n × (Fin (k + 1) → X) => (p.1, p.2 0)) (by fun_prop)
    have m1 := (measurable_inverse (hF 0)).comp (m0.prodMk measurable_fst)
    have m2 : Measurable fun (p : Vec n × (Fin (k + 1) → X)) (s : Fin k) => p.2 s.succ := by fun_prop
    exact measurable_finCons_pair.comp (m0.prodMk
      ((measurable_back k _ _ (fun s => hF s.succ) fun s => hA s.succ).comp (m1.prodMk m2)))

theorem pi_eq_map_cons {k : ℕ} (ξ : Fin (k + 1) → Measure X) [∀ s, IsProbabilityMeasure (ξ s)] :
    Measure.pi ξ = ((ξ 0).prod (Measure.pi fun s : Fin k => ξ s.succ)).map fun p => Fin.cons p.1 p.2 := by
  have := ((measurePreserving_piFinSuccAbove ξ 0).symm _).map_eq
  simp only [Fin.zero_succAbove] at this
  rw [← this]
  congr 1; funext p; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.consEquiv]

theorem map_eq_of_comp {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} {ν' : Measure γ} {f : α → β} {f' : α → γ} (hf : MeasurePreserving f μ ν)
    (hf' : MeasurePreserving f' μ ν') {G : β → δ} {G' : γ → δ} (hG : Measurable G) (hG' : Measurable G')
    (h : ∀ x, G (f x) = G' (f' x)) : ν.map G = ν'.map G' := by
  rw [← hf.map_eq, ← hf'.map_eq, Measure.map_map hG hf.measurable, Measure.map_map hG' hf'.measurable]
  exact congrArg (Measure.map · μ) (funext h)

theorem map_eq_scaled (τ : Measure X) [IsProbabilityMeasure τ] (R : X → Vec n ≃ₗᵢ[ℝ] Vec n) (mr : Measurable fun p : X × Vec n => R p.1 p.2)
    (h : ∀ u, Invariant 0 (τ.map (R · u))) (i : Fin n) (a : Vec n) : (sphereLaw n).map (‖a‖ • ·) = τ.map (R · a) := by
  obtain ⟨u, hu, e⟩ : ∃ u : Vec n, ‖u‖ = 1 ∧ ‖a‖ • u = a := by
    by_cases h : a = 0
    · exact ⟨axis i, by simp, by simp [h]⟩
    · exact ⟨‖a‖⁻¹ • a, norm_smul_inv_norm h, smul_inv_smul₀ (norm_ne_zero_iff.2 h) a⟩
  rw [← map_eq_sphereLaw τ R mr hu (h u), Measure.map_map (by fun_prop) (by exact mr.comp (f := fun g => (g, u)) (by fun_prop))]
  congr 1; funext g
  rw [Function.comp_apply, ← map_smul, e]

theorem law_back (a : Vec n) : ∀ (k o : ℕ) (h : o + k = n) (ξ : Fin k → Measure X) [∀ s, IsProbabilityMeasure (ξ s)]
    (F : Fin k → X → Vec n ≃ₗᵢ[ℝ] Vec n) (A : Fin k → Vec n → X → X), (∀ s : Fin k, Aim a ⟨o + s, by omega⟩ (ξ s) (F s) (A s)) →
    (((Measure.pi ξ).map fun g => (List.finRange k).foldr (fun s y => F s (g s) y) a).prod (Measure.pi ξ)).map
      (fun p => (back k F A p.1 p.2, p.1)) =
    (Measure.pi ξ).map fun g => (g, (List.finRange k).foldr (fun s y => F s (g s) y) a)
  | 0, o, h, ξ, _, F, A, _ => by
    simp only [List.finRange_zero, List.foldr_nil, back, Measure.map_const, measure_univ, one_smul, Measure.dirac_prod]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  | k + 1, o, h, ξ, _, F, A, hA => by
    have hA' : ∀ s : Fin k, Aim a ⟨o + 1 + s, by omega⟩ (ξ s.succ) (F s.succ) (A s.succ) := fun s => by
      convert hA s.succ using 2; rw [Fin.val_succ]; omega
    have ih := law_back a k (o + 1) (by omega) (fun s => ξ s.succ) (fun s => F s.succ) (fun s => A s.succ) hA'
    have inv := invariant_chain a k (o + 1) (by omega) (fun s => ξ s.succ) (fun s => F s.succ) fun s => (hA' s).step
    have mb := measurable_back k (fun s => F s.succ) (fun s => A s.succ) (fun s => (hA' s).step.meas) fun s => (hA' s).meas
    have mc : Measurable fun g : Fin k → X => (List.finRange k).foldr (fun s y => F s.succ (g s) y) a :=
      (measurable_chain (F := fun s : Fin k => F s.succ) (fun s => (hA' s).step.meas) _).comp
        (f := fun g : Fin k → X => (g, a)) (by fun_prop)
    have keeps (g : Fin k → X) := foldr_keeps (t := o + 1) (Q := fun s : Fin k => F s.succ (g s))
      (fun s i hi => (hA' s).step.fix _ i (hi.trans_le (Nat.le_add_right _ _))) a (List.finRange k)
    have mF := (hA 0).step.meas
    have mA := (hA 0).meas
    have mS := measurable_inverse mF
    have mk := measurable_finCons_pair (X := X) (k := k)
    simp only [List.finRange_succ, List.foldr_cons, List.foldr_map]
    set c := fun g : Fin k → X => (List.finRange k).foldr (fun s y => F s.succ (g s) y) a
    set τ := Measure.pi fun s : Fin k => ξ s.succ
    set b := back k (fun s => F s.succ) fun s => A s.succ
    have := (Measure.isProbabilityMeasure_map_iff (μ := τ) mc.aemeasurable).2 inferInstance
    have law := (hA 0).law (τ.map c) inv ((ae_map_iff mc.aemeasurable (measurableSet_keeps a _)).2
      (.of_forall fun g => ⟨(keeps g).1, fun i hi => (keeps g).2 i (Nat.lt_succ_of_le hi)⟩))
    have cons : MeasurePreserving (fun p : X × (Fin k → X) => (Fin.cons p.1 p.2 : Fin (k + 1) → X)) ((ξ 0).prod τ) (Measure.pi ξ) :=
      ⟨mk, (pi_eq_map_cons ξ).symm⟩
    have mt : Measurable fun g : Fin (k + 1) → X => F 0 (g 0) (c fun s => g s.succ) :=
      mF.comp (f := fun g : Fin (k + 1) → X => (g 0, c fun s => g s.succ)) ((measurable_pi_apply 0).prodMk (mc.comp (by fun_prop)))
    have first : (Measure.pi ξ).map (fun g => F 0 (g 0) (c fun s => g s.succ)) = ((ξ 0).prod (τ.map c)).map fun p => F 0 p.1 p.2 :=
      map_eq_of_comp cons ((MeasurePreserving.id (ξ 0)).prod ⟨mc, rfl⟩) mt mF fun _ => rfl
    have mg : Measurable fun g => (g, c g) := measurable_id.prodMk mc
    have mp : Measurable fun p : X × Vec n => (p.1, F 0 p.1 p.2) := measurable_fst.prodMk mF
    refine (congrArg (fun μ : Measure (Vec n) => (μ.prod (Measure.pi ξ)).map fun p => (back (k + 1) F A p.1 p.2, p.1)) first).trans ?_
    set μ := ((ξ 0).prod (τ.map c)).map fun p => F 0 p.1 p.2
    have mΦ : Measurable fun q : (X × Vec n) × (Fin k → X) =>
        ((Fin.cons q.1.1 (b ((F 0 q.1.1).symm q.1.2) q.2) : Fin (k + 1) → X), q.1.2) :=
      (mk.comp (measurable_fst.fst.prodMk (mb.comp ((mS.comp measurable_fst).prodMk measurable_snd)))).prodMk measurable_fst.snd
    have mΨ : Measurable fun q : X × (Fin k → X) × Vec n => ((Fin.cons q.1 q.2.1 : Fin (k + 1) → X), F 0 q.1 q.2.2) :=
      (mk.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk (mF.comp (measurable_fst.prodMk measurable_snd.snd))
    refine (map_eq_of_comp (((MeasurePreserving.id μ).prod cons).comp (measurePreserving_prodAssoc μ (ξ 0) τ))
      (MeasurePreserving.prod ⟨mA.prodMk measurable_fst, law⟩ (.id τ))
      ((measurable_back _ F A (fun s => (hA s).step.meas) fun s => (hA s).meas).prodMk measurable_fst) mΦ fun _ => rfl).trans ?_
    refine (map_eq_of_comp (MeasurePreserving.prod ⟨mp, rfl⟩ (.id τ))
      (((MeasurePreserving.id (ξ 0)).prod ⟨mb.prodMk measurable_fst, ih⟩).comp (measurePreserving_prodAssoc (ξ 0) (τ.map c) τ))
      mΦ mΨ fun _ => by simp [MeasurableEquiv.prodAssoc]).trans ?_
    exact map_eq_of_comp ((MeasurePreserving.id (ξ 0)).prod ⟨mg, rfl⟩) cons mΨ (measurable_id.prodMk mt) fun _ => rfl

end Glaze.Game.Heavy.Unwind
