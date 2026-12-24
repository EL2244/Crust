import LowerBounds.Squares.Witness.Close

/-!
# An engine that meets the hypotheses of the price at real sizes

It prepares `2 ^ 60` nonces of 2,816 coordinates, each a normal value rounded to a fine grid and written with 200 hidden
signs. The signs are digits of a normal value, so they are not uniform, and no opened square draws them. Half of the attempts
pass, and the view is within `2 ^ (-100)` of a normal simulation for all short shifts.
-/

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 512

noncomputable section

namespace LowerBounds.Squares.Witness

open MeasureTheory ProbabilityTheory InformationTheory MvPolynomial LowerBounds.Squares Classical
open scoped ENNReal NNReal

section Products

variable {J E : Type} [Fintype J] [MeasurableSpace E]

lemma pi_mono' (lam μ : J → Measure E) [∀ j, IsFiniteMeasure (μ j)] (h : ∀ j, lam j ≤ μ j) :
    Measure.pi lam ≤ Measure.pi μ := by
  have f1 : ∀ j, IsFiniteMeasure (lam j) := fun j => isFiniteMeasure_of_le _ (h j)
  have f2 : ∀ j (t : Bool), IsFiniteMeasure (if t then lam j else μ j - lam j) := fun j t => by
    split_ifs <;> infer_instance
  have e : μ = fun j => (if true then lam j else μ j - lam j) + if false then lam j else μ j - lam j := by
    funext j
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [add_comm, Measure.sub_add_cancel_of_le (h j)]
  rw [e, pi_add_eq_sum fun j (t : Bool) => if t then lam j else μ j - lam j]
  exact Finset.single_le_sum (f := fun Λ : J → Bool => Measure.pi fun j => if Λ j then lam j else μ j - lam j)
    (fun _ _ => bot_le) (Finset.mem_univ fun _ => true)

lemma pi_close (lam μ ρ : J → Measure E) [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ρ j)]
    (h1 : ∀ j, lam j ≤ μ j) (h2 : ∀ j, lam j ≤ ρ j) {η : ℝ} (η1 : η ≤ 1)
    (h3 : ∀ j, ENNReal.ofReal (1 - η) ≤ lam j Set.univ) {S : Set (J → E)} (hS : MeasurableSet S) :
    (Measure.pi μ).real S ≤ (Measure.pi ρ).real S + Fintype.card J * η := by
  have f1 : ∀ j, IsFiniteMeasure (lam j) := fun j => isFiniteMeasure_of_le _ (h1 j)
  have a1 : (Measure.pi lam).real Sᶜ ≤ (Measure.pi μ).real Sᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (pi_mono' lam μ h1 _)
  have a2 : (Measure.pi lam).real S ≤ (Measure.pi ρ).real S :=
    ENNReal.toReal_mono (measure_ne_top _ _) (pi_mono' lam ρ h2 _)
  have a3 := probReal_add_probReal_compl (μ := Measure.pi μ) hS
  have a4 := measureReal_add_measureReal_compl (μ := Measure.pi lam) hS
  have a5 : (1 - η) ^ Fintype.card J ≤ (Measure.pi lam).real Set.univ := by
    rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), Measure.pi_univ, ENNReal.ofReal_pow (by linarith),
      ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun j _ => h3 j
  have a6 := one_add_mul_le_pow (a := -η) (by linarith) (Fintype.card J)
  rw [← sub_eq_add_neg] at a6
  linarith

lemma bind_pi {R : Type} [Fintype R] [MeasurableSpace R] [DiscreteMeasurableSpace R] (P : Measure R)
    [IsProbabilityMeasure P] (κ : J → R → Measure E) [∀ j r, IsProbabilityMeasure (κ j r)] :
    (Measure.pi fun _ : J => P).bind (fun r => Measure.pi fun j => κ j (r j)) = Measure.pi fun j => P.bind (κ j) := by
  have : ∀ j, IsProbabilityMeasure (P.bind (κ j)) := fun j => ⟨by
    rw [Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]; simp⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) Measurable.of_discrete.aemeasurable, lintegral_fintype]
  simp only [Measure.bind_apply (hs _) Measurable.of_discrete.aemeasurable, lintegral_fintype, Measure.pi_pi,
    Measure.pi_singleton, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

end Products

/-- Squares of all cells, shown as 1. -/
def allOnes (Cell : Type) [Fintype Cell] : List (Shown ℚ Cell) := Finset.univ.toList.map fun a => ⟨X a ^ 2, 1⟩

lemma solves_allOnes {Cell F : Type} [Fintype Cell] [Field F] [Algebra ℚ F] (x : Cell → F) :
    Solves (allOnes Cell) x ↔ ∀ i, x i = 1 ∨ x i = -1 := by
  simp only [Solves, allOnes, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, map_pow, aeval_X, map_one]
  exact forall_congr' fun i => by rw [sq]; exact mul_self_eq_one_iff

/-- Each coordinate of each nonce is written in binary with 200 hidden signs. -/
def fineEngine (J K : ℕ) : Engine ℚ (Fin (J * K) × Fin (199 + 1)) (Fin J → Fin K → Pat) Unit (J * K) (J * K * 200) where
  cells r c := if r (finProdFinEquiv.symm c.1).1 (finProdFinEquiv.symm c.1).2 c.2 then 1 else -1
  shown _ := ()
  list _ := allOnes _
  roots _ := Finset.univ
  poly _ i := ∑ k : Fin (199 + 1), 2 ^ (k : ℕ) * X (i, k)
  lift _ p i := p i * δ
  solves r := (solves_allOnes _).mpr fun i => by split_ifs <;> simp
  few _ := by simp
  triangular _ := by
    unfold allOnes
    induction (Finset.univ : Finset (Fin (J * K) × Fin (199 + 1))).toList with
    | nil => exact Triangular.nil
    | cons a l ih => exact Triangular.square a 1 ih (by simp)
  squares _ a _ := ⟨1, by simp [allOnes]⟩
  pinned _ := by
    refine ((Set.Finite.pi' fun _ : Fin (J * K) × Fin (199 + 1) =>
      Set.toFinite ({1, -1} : Set (AlgebraicClosure ℚ))).image (nonceAt fun i : Fin (J * K) =>
        (∑ k : Fin (199 + 1), 2 ^ (k : ℕ) * X (i, k) : MvPolynomial _ ℚ))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, fun i => by simpa using (solves_allOnes x).mp hx i, rfl⟩

lemma fineEngine_nonce (J K : ℕ) (r : Fin J → Fin K → Pat) (j : Fin J) :
    (fineEngine J K).attemptNonce r j = fun i => real (r j i) := by
  funext i
  simp only [Engine.attemptNonce, Engine.nonce, fineEngine, nonceAt, real, val, map_sum, map_mul, map_pow, aeval_X,
    Equiv.symm_apply_apply, map_ofNat]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

theorem fineEngine_meets {J K : ℕ} (hJ : J = 2 ^ 60) (hK : K = 2816) :
    ∃ (P : Measure (Fin J → Fin K → Pat)) (Ω : Measure (Unit × (Fin J → Bool × (Fin K → ℝ)))),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Ω ∧
      (∀ j, (2816 : ℝ) ≤ ∫ r, relSq (fun _ => 1) ((fineEngine J K).attemptNonce r j) ∂P) ∧
      (∀ r j, relSq (fun _ => 1) ((fineEngine J K).attemptNonce r j) ≤ 16384 ^ 2) ∧
      (∀ r j ν, relSq (fun _ => 1) ν ≤ (1 / 2 ^ 22) ^ 2 →
        1 / 2 * Real.exp (logRatio (fun _ => 1) ((fineEngine J K).attemptNonce r j) ν) ≤ 1) ∧
      ∀ ν : Fin J → Fin K → ℝ, (∀ j, relSq (fun _ => 1) (ν j) ≤ (1 / 2 ^ 22) ^ 2) → ∀ S, MeasurableSet S →
        (viewDist P (fineEngine J K).shown (fineEngine J K).attemptNonce (fun _ => 1) (fun _ => 1 / 1) (1 / 2) ν).real S ≤
          1 * Ω.real S ^ (1 : ℝ) + 1 / 2 ^ 100 := by
  have hK' : Fintype.card (Fin K) = 2816 := by rw [Fintype.card_fin, hK]
  have rm : Measurable fun (X : Fin K → ℝ) i => round (X i) :=
    Measurable.of_eval fun i => measurable_round.comp (measurable_pi_apply i)
  set P1 : Measure (Fin K → Pat) := (normal fun _ => 1).map fun X i => round (X i) with hP1
  have p1 : IsProbabilityMeasure P1 := (Measure.isProbabilityMeasure_map_iff rm.aemeasurable).2 inferInstance
  have prob : ∀ (b : Fin K → ℝ≥0) (q : ℝ) m, 0 ≤ q → q ≤ 1 → IsProbabilityMeasure (outcome b q m) := fun b q m h0 h1 =>
    ⟨by
      simp only [outcome, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
        Measure.map_apply (by fun_prop : Measurable fun ζ : Fin K → ℝ => (true, m + ζ)) MeasurableSet.univ,
        Set.preimage_univ]
      rw [← ENNReal.ofReal_add h0 (by linarith)]; simp⟩
  have pR := prob (fun _ => 2) (1 / 2) 0 (by norm_num) (by norm_num)
  have mk : Measurable (Prod.mk () : (Fin J → Bool × (Fin K → ℝ)) → _) := by fun_prop
  refine ⟨Measure.pi fun _ => P1, (Measure.pi fun _ => outcome (fun _ => 2) (1 / 2) 0).map (Prod.mk ()),
    inferInstance, (Measure.isProbabilityMeasure_map_iff mk.aemeasurable).2 inferInstance, fun j => ?_, fun r j => ?_, fun r j ν hν => ?_,
    fun ν hν S hS => ?_⟩
  · simp only [fineEngine_nonce]
    have p0 : ∀ p : Fin K → Pat, 0 ≤ relSq (fun _ => 1) fun i => real (p i) :=
      fun p => Finset.sum_nonneg fun i _ => by positivity
    rw [integral_comp_eval (μ := fun _ : Fin J => P1) (i := j) (f := fun p => relSq (fun _ => 1) fun i => real (p i))
      Measurable.of_discrete.aestronglyMeasurable, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg p0),
      ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ p0), hP1,
      lintegral_map Measurable.of_discrete rm]
    exact mean_fine hK'
  · rw [fineEngine_nonce]; exact relSq_real hK' _
  · rw [fineEngine_nonce]; exact test_fine hK' hν _
  · set κ : Fin J → (Fin K → Pat) → Measure (Bool × (Fin K → ℝ)) :=
      fun j p => attempt (fun _ => 1) (fun _ => 1) (1 / 2) (fun i => real (p i)) (ν j) with hκ
    have pκ : ∀ j p, IsProbabilityMeasure (κ j p) := fun j p => prob _ _ _ (by positivity) (test_fine hK' (hν j) p)
    have pb : ∀ j, IsProbabilityMeasure (P1.bind (κ j)) := fun j => ⟨by
      rw [Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]; simp⟩
    have e : viewDist (Measure.pi fun _ => P1) (fineEngine J K).shown (fineEngine J K).attemptNonce (fun _ => 1)
        (fun _ => 1 / 1) (1 / 2) ν S = (Measure.pi fun j => P1.bind (κ j)) (Prod.mk () ⁻¹' S) := by
      rw [← bind_pi, viewDist, Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
        Measure.bind_apply (mk hS) Measurable.of_discrete.aemeasurable]
      refine lintegral_congr fun r => ?_
      simp only [fineEngine_nonce, div_one]
      exact Measure.map_apply mk hS
    choose lam l1 l2 l3 using fun j => common_part hK' (hν j)
    have := pi_close lam (fun j => P1.bind (κ j)) (fun _ => outcome (fun _ => 2) (1 / 2) 0)
      (fun j => Measure.le_iff.mpr fun s hs => by
        rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable, hP1, lintegral_map Measurable.of_discrete rm]
        exact l1 j s hs) l2 (by norm_num) l3 (mk hS)
    rw [Real.rpow_one, one_mul, measureReal_def, e, measureReal_def, Measure.map_apply mk hS]
    refine this.trans (add_le_add le_rfl ?_)
    rw [Fintype.card_fin, hJ]
    norm_num

/-- The price applies to this engine, and asks for 0.498 squares a shown coordinate at ratio 1. -/
theorem fineEngine_price {J : ℕ} (hJ : J = 2 ^ 60) :
    (J : ℝ) * (1 / 2) * 2816 * (Real.logb 2 (1 + (1 : ℝ≥0)) / 2 - 0.002) ≤ (J * 2816 * 200 : ℕ) := by
  obtain ⟨P, Ω, _, _, h1, h2, h3, h4⟩ := fineEngine_meets hJ (K := 2816) rfl
  exact price ℚ _ _ _ J _ (fineEngine J 2816) P 1 1 (1 / 2) (1 / 2 ^ 22) 16384 one_pos le_rfl (by norm_num)
    (by rw [hJ]; norm_num) (by rw [hJ]; norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 Ω
    (Or.inr ⟨1, 1, 1 / 2 ^ 100, zero_le_one, one_pos, le_rfl, by norm_num, by positivity, le_rfl, h4⟩)

end LowerBounds.Squares.Witness

end
