import Whiteout.Statement.Simulator.Draws
import Whiteout.Hints.Order
/-! # Splitting a hint off a noisy copy -/

open MeasureTheory ProbabilityTheory Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
noncomputable def Dl (C : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) : Matrix ι ι ℝ := Cᵀ * Γ⁻¹ * C
lemma linK_apply (M : Matrix κ ι ℝ) (S : Matrix κ κ ℝ) (V : E ι) : linK M S V = N (mv M V) S := rfl

noncomputable def Br (P : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) :
    Kernel (E ι) (E κ) := linK (C * P⁻¹) (Γ - C * P⁻¹ * Cᵀ)

instance (P : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) : IsMarkovKernel (Br P C Γ) := by
  unfold Br; infer_instance

lemma compProd_linK (μ : Measure (E ι)) [IsProbabilityMeasure μ] (M : Matrix κ ι ℝ)
    (S : Matrix κ κ ℝ) :
    μ ⊗ₘ linK M S = (μ.prod (N 0 S)).map (fun p => (p.1, mv M p.1 + p.2)) := by
  have hf : Measurable (fun p : E ι × E κ => (p.1, mv M p.1 + p.2)) := by fun_prop
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
  congr 1 with V
  have e : N (mv M V) S = (N 0 S).map (fun x => mv M V + x) := by rw [N_map_add, add_zero]
  rw [linK_apply, e, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

lemma inv_facts {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    P * P⁻¹ = 1 ∧ P⁻¹ * P = 1 ∧ P⁻¹ᵀ = P⁻¹ ∧ Pᵀ = P := by
  have hu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have ht : Pᵀ = P := by simpa using hP.isHermitian.eq
  exact ⟨mul_nonsing_inv P hu, nonsing_inv_mul P hu, by rw [transpose_nonsing_inv, ht], ht⟩

theorem bridge {P : Matrix ι ι ℝ} {Γ : Matrix κ κ ℝ} (C : Matrix κ ι ℝ) (hP : P.PosDef)
    (hΓ : Γ.PosDef) (hD : (P - Dl C Γ).PosSemidef) (s : E ι) :
    (N (mv P s) P ⊗ₘ Br P C Γ).map (fun p => (p.2, p.1 - aMap C Γ p.2)) =
      (N (mv C s) Γ).prod (N (mv (P - Dl C Γ) s) (P - Dl C Γ)) := by
  obtain ⟨p1, p2, p3, p4⟩ := inv_facts hP
  obtain ⟨g1, g2, g3, g4⟩ := inv_facts hΓ
  have hS : (Γ - C * P⁻¹ * Cᵀ).PosSemidef := bridge_cov_psd hP hΓ hD
  have c1 : ∀ {γ : Type} (X : Matrix ι γ ℝ), P * (P⁻¹ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, p1, Matrix.one_mul]
  have c2 : ∀ {γ : Type} (X : Matrix ι γ ℝ), P⁻¹ * (P * X) = X := fun X => by
    rw [← Matrix.mul_assoc, p2, Matrix.one_mul]
  have c3 : ∀ {γ : Type} (X : Matrix κ γ ℝ), Γ * (Γ⁻¹ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, g1, Matrix.one_mul]
  have c4 : ∀ {γ : Type} (X : Matrix κ γ ℝ), Γ⁻¹ * (Γ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, g2, Matrix.one_mul]
  have key := gauss_pair_map (μ₁ := mv P s) (μ₂ := (0 : E κ)) hP.posSemidef hS
    (C * P⁻¹) (1 : Matrix κ κ ℝ) (1 - Cᵀ * Γ⁻¹ * (C * P⁻¹)) (-(Cᵀ * Γ⁻¹))
    (by
      simp only [transpose_sub, transpose_mul, transpose_neg, transpose_one, transpose_transpose,
        p3, g3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc, Matrix.one_mul,
        Matrix.mul_one, c1, c2, c3, c4, p1, p2]
      abel)
  have e1 : C * P⁻¹ * P * (C * P⁻¹)ᵀ + 1 * (Γ - C * P⁻¹ * Cᵀ) * (1 : Matrix κ κ ℝ)ᵀ = Γ := by
    simp only [transpose_mul, transpose_one, p3, Matrix.mul_assoc, Matrix.one_mul,
      Matrix.mul_one, c1, c2]
    abel
  have e2 : (1 - Cᵀ * Γ⁻¹ * (C * P⁻¹)) * P * (1 - Cᵀ * Γ⁻¹ * (C * P⁻¹))ᵀ +
      -(Cᵀ * Γ⁻¹) * (Γ - C * P⁻¹ * Cᵀ) * (-(Cᵀ * Γ⁻¹))ᵀ = P - Dl C Γ := by
    simp only [Dl, transpose_sub, transpose_mul, transpose_neg, transpose_one, transpose_transpose,
      p3, g3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.one_mul, Matrix.mul_one, c1, c2, c3, c4, p1, p2, neg_neg]
    abel
  have e3 : mv (C * P⁻¹) (mv P s) + mv (1 : Matrix κ κ ℝ) 0 = mv C s := by
    rw [← mv_mul, Matrix.mul_assoc, p2]; simp
  have e4 : mv (1 - Cᵀ * Γ⁻¹ * (C * P⁻¹)) (mv P s) + mv (-(Cᵀ * Γ⁻¹)) 0 = mv (P - Dl C Γ) s := by
    rw [← mv_mul, Matrix.sub_mul, Matrix.one_mul, Dl]
    simp only [Matrix.mul_assoc, p2, Matrix.mul_one, map_zero, add_zero]
  rw [e1, e2, e3, e4] at key
  have hm : Measurable (fun p : E ι × E κ => (p.2, p.1 - aMap C Γ p.2)) := by
    unfold aMap; fun_prop
  rw [← key, Br, compProd_linK, Measure.map_map hm (by fun_prop)]
  congr 1
  ext1 p
  simp only [Function.comp, aMap, mv_one, mv_sub, mv_neg, mv_mul, map_add, Prod.mk.injEq, true_and]
  abel

theorem bridge_refund {P : Matrix ι ι ℝ} {Γ : Matrix κ κ ℝ} (C : Matrix κ ι ℝ) (hP : P.PosDef)
    (hΓ : Γ.PosDef) (s : E ι) :
    ((N (mv C s) Γ).prod (N (mv P s) P)).map (fun p => (p.2 + aMap C Γ p.1, p.1)) =
      N (mv (P + Dl C Γ) s) (P + Dl C Γ) ⊗ₘ Br (P + Dl C Γ) C Γ := by
  have hP' : (P + Dl C Γ).PosDef := hP.add_posSemidef (delta_psd C hΓ)
  have h := bridge C hP' hΓ (by simpa using hP.posSemidef) s
  rw [add_sub_cancel_right] at h
  have hm : Measurable (fun p : E ι × E κ => (p.2, p.1 - aMap C Γ p.2)) := by
    unfold aMap; fun_prop
  have hm' : Measurable (fun p : E κ × E ι => (p.2 + aMap C Γ p.1, p.1)) := by
    unfold aMap; fun_prop
  rw [← h, Measure.map_map hm' hm]
  have : ((fun p : E κ × E ι => (p.2 + aMap C Γ p.1, p.1)) ∘
      fun p : E ι × E κ => (p.2, p.1 - aMap C Γ p.2)) = id := by
    ext1 p; simp
  rw [this, Measure.map_id]

theorem one_hint {P : Matrix ι ι ℝ} (hP : P.PosDef) (s : E ι) :
    (N s P⁻¹).map (mv P) = N (mv P s) P := by
  obtain ⟨p1, p2, p3, p4⟩ := inv_facts hP
  rw [gauss_map hP.inv.posSemidef, p1, p4, Matrix.one_mul]

end AdaptiveHints.Proof
