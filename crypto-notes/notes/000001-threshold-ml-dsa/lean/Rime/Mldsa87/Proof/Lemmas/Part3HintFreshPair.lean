import Rime.Proof.Lemmas.Gaussian.HintDefs2
open Common Common.Smoothing Rime.Lemmas.Binding Rime.Lemmas.GadgetBinding

open scoped ENNReal BigOperators Classical Matrix
open Finset

namespace Rime.Lemmas.GaussianHints
open Common (Fq)
open Common.Smoothing (Rq nega rmul)
open Rime.Lemmas.GadgetBinding.Fresh (nq)
open Rime.Lemmas.Ring

namespace FreshP
variable {k l : ℕ}

theorem actA_apply (A : Ring.Mat k l) (y : Fin l × Fin 256 → ℤ) (p : Fin k × Fin 256) :
    actA A y p = (∑ c, rmul (A p.1 c) (fun i => (y (c, i) : Fq))) p.2 := by
  rw [Finset.sum_apply]
  simp only [actA, matA, Matrix.mulVec, dotProduct, rmul, Fintype.sum_prod_type]

theorem actA_sub (A : Ring.Mat k l) (y y' : Fin l × Fin 256 → ℤ) : actA A (y - y') = actA A y - actA A y' := by
  simp only [actA]
  rw [← Matrix.mulVec_sub]
  congr 1
  funext p
  simp

theorem actA_zero (y : Fin l × Fin 256 → ℤ) : actA (0 : Ring.Mat k l) y = 0 := by
  funext p
  rw [actA_apply]
  simp [rmul_zero_left]

theorem card_close_le (B e s j N : ℕ) (hj : s ^ 256 < q ^ (2 * (j + 1))) (hN : k * (256 - j) = N)
    (he : e ≤ N) (Δ : Fin l × Fin 256 → ℤ) (h0 : Δ ≠ 0) (hs : ∑ p, Δ p ^ 2 ≤ s) :
    {A : Ring.Mat k l | Close (B : ℤ) e (actA A Δ)}.ncard * q ^ N ≤
      N.choose e * (q ^ e * (2 * B + 1) ^ (N - e)) * Nat.card (Ring.Mat k l) := by
  obtain ⟨⟨l0, i0⟩, hp⟩ := Function.ne_iff.mp h0
  have hD : (fun i => Δ (l0, i)) ≠ 0 := fun h => hp (congrFun h i0)
  have hs' : ∑ i, Δ (l0, i) ^ 2 ≤ s := by
    rw [Fintype.sum_prod_type] at hs
    exact (Finset.single_le_sum (f := fun c => ∑ i, Δ (c, i) ^ 2)
      (fun c _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ l0)).trans hs
  have hr := Fresh.rank_nega_ge _ hD s j hs' hj
  obtain ⟨a, ha, hon⟩ := Fresh.exists_onto_rows _ (256 - j) hr
  let Φ : Ring.Mat k l →+ (Fin k × Fin (256 - j) → Fq) :=
    { toFun := fun A p => actA A Δ (p.1, a p.2)
      map_zero' := by
        funext p; rw [actA_zero]; rfl
      map_add' := by
        intro A A'; funext p
        simp only [actA_apply, Pi.add_apply, rmul_add_left, Finset.sum_add_distrib] }
  have hΦ : Function.Surjective Φ := by
    intro t
    choose x hx using fun r : Fin k => hon fun i => t (r, i)
    refine ⟨fun r => Pi.single l0 (x r), ?_⟩
    funext ⟨r, i⟩
    change actA (fun r => Pi.single l0 (x r)) Δ (r, a i) = t (r, i)
    rw [actA_apply]
    change (∑ c, rmul ((Pi.single l0 (x r) : Fin l → Rq) c) (fun j => (Δ (c, j) : Fq))) (a i) = t (r, i)
    rw [Finset.sum_eq_single l0 (fun c _ hc => by rw [Pi.single_eq_of_ne hc, rmul_zero_left])
      (fun h => absurd (mem_univ _) h), Pi.single_eq_same, rmul_comm]
    exact hx r i
  have hc : Fintype.card (Fin k × Fin (256 - j)) = N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hN]
  have := Fresh.ncard_mostly_in_le Φ hΦ {z : Fq | nq z ≤ B} (2 * B + 1) e
    (Fresh.card_small B) (by rw [hc]; exact he) {A : Ring.Mat k l | Close (B : ℤ) e (actA A Δ)} (by
      intro A hA
      refine le_trans ?_ (show {p | ¬ nq (actA A Δ p) ≤ B}.ncard ≤ e from hA)
      refine Set.ncard_le_ncard_of_injOn (fun i => (i.1, a i.2)) (fun i hi => hi) ?_ (Set.toFinite _)
      rintro ⟨r, i⟩ - ⟨r', i'⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [h.1, ha h.2])
  rwa [hc, Nat.card_zmod] at this

theorem card_bad_le (Y : Finset (Fin l × Fin 256 → ℤ)) (B e s j N c : ℕ) (hj : s ^ 256 < q ^ (2 * (j + 1)))
    (hN : k * (256 - j) = N) (he : e ≤ N) (hs : ∀ y ∈ Y, ∀ y' ∈ Y, ∑ p, (y - y') p ^ 2 ≤ s)
    (hnum : #Y ^ 2 * (N.choose e * (q ^ e * (2 * B + 1) ^ (N - e))) * c ≤ q ^ N) :
    {A : Ring.Mat k l | ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y' ∧ Close (B : ℤ) e (actA A (y - y'))}.ncard * c ≤
      Nat.card (Ring.Mat k l) :=
  Fresh.union_cancel Y _ _ _ _ (pow_pos (Fact.out : q.Prime).pos _)
    (fun y hy y' hy' hne => card_close_le B e s j N hj hN he _ (sub_ne_zero.mpr hne) (hs y hy y' hy')) hnum

theorem prA_le (E : Ring.Mat k l → Prop) (n : ℕ) (h : {A | E A}.ncard * 2 ^ n ≤ Nat.card (Ring.Mat k l)) :
    prA k l E ≤ 2⁻¹ ^ n := by
  have hset : {A | E A} = ↑(univ.filter E) := by ext A; simp
  rw [hset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h
  have h' : ((#(univ.filter E) : ℕ) : ℝ≥0∞) * 2 ^ n ≤ (Fintype.card (Ring.Mat k l) : ℝ≥0∞) := by
    exact_mod_cast h
  rw [prA, Ex, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, ind, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← ENNReal.inv_pow, ENNReal.le_inv_iff_mul_le,
    mul_right_comm]
  calc _ ≤ (Fintype.card (Ring.Mat k l) : ℝ≥0∞) * (Fintype.card (Ring.Mat k l) : ℝ≥0∞)⁻¹ := by gcongr
    _ = 1 := ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)

end FreshP
end Rime.Lemmas.GaussianHints
