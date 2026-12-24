import Moulin.Model.Renyi.Defs

open Finset

namespace MoulinTracked.Proof.Lines18.Quad

open Moulin.Proof.Renyi

variable {Pt : Type} [Fintype Pt] [DecidableEq Pt]

theorem hoelder {I : Type} [Fintype I] (w A : I → ℝ) (Z : I → (Pt → Bool) → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hZ : ∀ i ζ, 0 ≤ Z i ζ) (hA : ∀ i, avg (Z i) ≤ Real.exp (A i)) :
    avg (fun ζ => ∏ i, Z i ζ ^ w i) ≤ Real.exp (∑ i, w i * A i) := by
  have e : ∀ ζ, ∏ i, Z i ζ ^ w i ≤ Real.exp (∑ i, w i * A i) * ∑ i, w i * (Z i ζ / Real.exp (A i)) := fun ζ => by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.geom_mean_le_arith_mean_weighted univ w
      (fun i => Z i ζ / Real.exp (A i)) (fun i _ => hw i) h1 fun i _ => div_nonneg (hZ i ζ) (Real.exp_pos _).le)
      (Real.exp_pos _).le)
    rw [Real.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [Real.div_rpow (hZ i ζ) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm (A i), mul_div_cancel₀ _ (Real.exp_pos _).ne']
  unfold avg at hA ⊢
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun ζ _ => e ζ).trans ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← one_mul (2 ^ Fintype.card Pt : ℝ), ← h1, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum, ← sum_div]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (Real.exp_pos _)).2 ((div_le_iff₀ (by positivity)).1 (hA i))) (hw i)

lemma avg_comp {X : Type} [Fintype X] [DecidableEq X] {e : X → Pt} (he : Function.Injective e) (F : (X → Bool) → ℝ) :
    avg (fun ζ : Pt → Bool => F (ζ ∘ e)) = avg F := by
  classical
  let Y := {P : Pt // P ∉ Set.range e}
  let q : X ⊕ Y ≃ Pt := (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl Y)).trans (Equiv.sumCompl _)
  have hc : Fintype.card Pt = Fintype.card X + Fintype.card Y := by rw [← Fintype.card_congr q, Fintype.card_sum]
  let r : (X → Bool) × (Y → Bool) ≃ (Pt → Bool) :=
    (Equiv.sumArrowEquivProdArrow X Y Bool).symm.trans (q.arrowCongr (Equiv.refl Bool))
  have hr : ∀ p, r p ∘ e = p.1 := fun p => funext fun x => by
    have : q.symm (e x) = .inl x := q.symm_apply_eq.2 rfl
    simp only [r, Equiv.trans_apply, Function.comp, Equiv.arrowCongr_apply, Equiv.coe_refl, id, this]
    rfl
  unfold avg
  rw [← r.sum_comp, hc]
  simp only [hr, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, ← mul_sum]
  push_cast
  rw [pow_add]
  field_simp

theorem avg_prod {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X] (pt : L → X → Pt)
    (h : ∀ l k l' k', pt l k = pt l' k' → l = l' ∧ k = k') (g : L → (X → Bool) → ℝ) :
    avg (fun ζ : Pt → Bool => ∏ l, g l fun k => ζ (pt l k)) = ∏ l, avg (g l) := by
  have := avg_comp (e := fun p : L × X => pt p.1 p.2) (fun p p' e => Prod.ext (h _ _ _ _ e).1 (h _ _ _ _ e).2)
    fun η => ∏ l, g l fun k => η (l, k)
  refine this.trans ?_
  unfold avg
  rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ, prod_const, ← pow_mul, Fintype.card_prod, card_univ,
    mul_comm, ← (Equiv.curry L X Bool).symm.sum_comp]
  rfl

theorem split {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X] (pt : L → X → Pt) (dr : L → Fin 18)
    (h : ∀ l k l' k', dr l = dr l' → pt l k = pt l' k' → l = l' ∧ k = k') (y s : L → (X → Bool) → ℝ)
    (y0 : ∀ l ζ, 0 ≤ y l ζ) {κ q : ℝ} {f : ℕ} {Φ : L → ℝ} (hf : 18 < f)
    (hQ : avg (fun ζ : Pt → Bool => Real.exp (f / (f - 18) * κ * ∑ l, s l fun k => ζ (pt l k))) ≤ Real.exp q)
    (hL : ∀ l, avg (fun ζ => y l ζ ^ f * Real.exp (-(f * κ * s l ζ))) ≤ Real.exp (Φ l)) :
    avg (fun ζ : Pt → Bool => ∏ l, y l fun k => ζ (pt l k)) ≤ Real.exp ((f - 18) / f * q + (∑ l, Φ l) / f) := by
  have f1 : (18 : ℝ) < f := by exact_mod_cast hf
  have f0 : (f : ℝ) ≠ 0 := by linarith
  have f2 : (f : ℝ) - 18 ≠ 0 := by linarith
  let g : L → (X → Bool) → ℝ := fun l ζ => y l ζ ^ f * Real.exp (-(f * κ * s l ζ))
  have g0 : ∀ l ζ, 0 ≤ g l ζ := fun l ζ => mul_nonneg (pow_nonneg (y0 l ζ) _) (Real.exp_pos _).le
  have key := hoelder (I := Option (Fin 18)) (fun i => i.elim ((f - 18) / f) fun _ => 1 / f)
    (fun i => i.elim q fun d => ∑ l : {l // dr l = d}, Φ l)
    (fun i ζ => i.elim (Real.exp (f / (f - 18) * κ * ∑ l, s l fun k => ζ (pt l k)))
      fun d => ∏ l : {l // dr l = d}, g l fun k => ζ (pt l k))
    (fun i => by cases i <;> simp only [Option.elim] <;> [exact div_nonneg (by linarith) (by linarith); positivity])
    (by rw [Fintype.sum_option]; simp only [Option.elim, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp; push_cast; ring)
    (fun i ζ => by cases i; exacts [(Real.exp_pos _).le, prod_nonneg fun l _ => g0 _ _])
    (fun i => by
      cases i with
      | none => exact hQ
      | some d =>
        refine (avg_prod (fun (l : {l // dr l = d}) k => pt l k) (fun l k m j e => ?_) fun l => g l).trans_le ?_
        · have := h _ _ _ _ (l.2.trans m.2.symm) e
          exact ⟨Subtype.ext this.1, this.2⟩
        · show _ ≤ Real.exp (∑ l : {l // dr l = d}, Φ l)
          rw [Real.exp_sum]
          exact prod_le_prod₀ (fun l _ => div_nonneg (sum_nonneg fun ζ _ => g0 _ _) (by positivity)) fun l _ => hL l)
  refine le_trans (le_of_eq (congrArg avg (funext fun ζ => ?_))) (key.trans (le_of_eq (congrArg Real.exp ?_)))
  · rw [Fintype.prod_option]
    simp only [Option.elim]
    rw [Real.finsetProd_rpow _ _ (fun d _ => prod_nonneg fun l _ => g0 _ _),
      Fintype.prod_fiberwise dr fun l => g l fun k => ζ (pt l k),
      ← Real.finsetProd_rpow _ _ (fun l _ => g0 _ _), ← Real.exp_mul, mul_sum, sum_mul, Real.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    rw [Real.mul_rpow (pow_nonneg (y0 _ _) _) (Real.exp_pos _).le, ← Real.exp_mul, one_div,
      Real.pow_rpow_inv_natCast (y0 _ _) (by omega), mul_left_comm, ← Real.exp_add]
    rw [show ∀ x : ℝ, f / (f - 18) * κ * x * ((f - 18) / f) + -(f * κ * x) * (f : ℝ)⁻¹ = 0 from fun x => by
      field_simp; ring, Real.exp_zero, mul_one]
  · rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [← mul_sum, Fintype.sum_fiberwise dr Φ]
    ring

end MoulinTracked.Proof.Lines18.Quad
