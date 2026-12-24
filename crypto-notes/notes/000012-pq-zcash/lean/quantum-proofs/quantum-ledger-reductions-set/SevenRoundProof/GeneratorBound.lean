import PolyMultipliers.DirectTestBound
/-! A bound for any generator G whose nonzero combinations vanish with chance at most δ. -/
open Polynomial Finset Module Submodule Matrix
open scoped Classical
namespace PolyMultLevels
variable {B K W V : Type} (E : Type) [Field B] [Field K] [Field E] [Algebra B K] [Algebra B E] [Fintype W] [Fintype K] [Fintype V]
  {Dom : Finset B} {k r As : ℕ} {Xb : Fin (r + 1) → K[X]} (G : V → W → K) {δ : ℝ} (δ0 : 0 ≤ δ)
  (hG : ∀ a : W → K, ¬ (∀ i, a i = 0) → Pr (fun α => ∑ i, a i * G α i = 0) ≤ δ)
include δ0 hG
theorem one_gen (Λ : W → K[X] →ₗ[K] K) (Λ₀ : K[X] → K)
    (h : ∀ J, finrank K (KJ Λ Xb J) + #J ≤ r + 1) :
    Pr (fun χ : Fin (r + 1) → K × V => ∀ f : K[X], f.degree < (r + 1 : ℕ) →
      ∑ i, Λ i ((∑ j, C ((χ j).1 * G (χ j).2 i) * Xb j) * f) = Λ₀ f) ≤
      (1 / Fintype.card K + δ) ^ (r + 1) := by
  obtain ⟨c, hc⟩ : ∃ c : (Fin (r + 1) → K) → Fin (r + 1) → W → K, ∀ φ j i,
    c φ j i = Λ i (Xb j * ∑ t, C (φ t) * X ^ (t : ℕ)) := ⟨_, fun _ _ _ => rfl⟩
  have h1 : ∀ a : W → K, Pr (fun α : V => ∑ i, a i * G α i = 0) ≤
      (if ∀ i, a i = 0 then 1 else 0) + δ := fun a => by
    split_ifs with ha
    · exact (Pr_le_one _).trans (le_add_of_nonneg_right δ0)
    · rw [zero_add]; exact hG a ha
  have h2 : ∀ α : Fin (r + 1) → V, Pr (fun ξ : Fin (r + 1) → K => ∀ f : K[X], f.degree < (r + 1 : ℕ) →
      ∑ i, Λ i ((∑ j, C (ξ j * G (α j) i) * Xb j) * f) = Λ₀ f) ≤
      Pr fun φ : Fin (r + 1) → K => ∀ j, ∑ i, c φ j i * G (α j) i = 0 := fun α => by
    refine Pr_system' (fun t j : Fin (r + 1) => ∑ i, Λ i (Xb j * X ^ (t : ℕ)) * G (α j) i)
      (fun t => Λ₀ (X ^ (t : ℕ))) (Equiv.refl _) (Equiv.refl _) (fun ξ hξ t => ?_) fun φ hφ j => ?_
    · rw [← hξ _ (X_lt t)]
      simp only [lin_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).trans (sum_congr rfl fun _ _ => by
        rw [Equiv.refl_apply]; ring)
    · rw [← hφ j]
      simp only [hc, lin_mon, Finset.sum_mul, Equiv.refl_apply]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h3 : ∀ φ, Pr (fun α : Fin (r + 1) → V => ∀ j, ∑ i, c φ j i * G (α j) i = 0) ≤
      ∏ j, ((if ∀ i, c φ j i = 0 then 1 else 0) + δ) := fun φ => by
    have := (Pr_pi fun j (α : V) => ∑ i, c φ j i * G α i = 0).trans_le
      (prod_le_prod₀ (fun _ _ => Pr_nonneg _) fun j _ => h1 _)
    convert this
  have h4 : ∀ J : Finset (Fin (r + 1)), (∑ φ, ∏ j ∈ J, if ∀ i, c φ j i = 0 then (1 : ℝ) else 0) /
      Fintype.card (Fin (r + 1) → K) ≤ (1 / Fintype.card K) ^ #J := fun J => by
    refine le_trans (le_of_eq ?_) (Pr_space (A := KJ Λ Xb J) inf_le_left (h J))
    simp only [Pr_eq_sum, prod_boole, mem_KJ, hc, degree_sum_fin_lt, true_and]
    congr!
  refine le_trans (b := Pr fun p : (Fin (r + 1) → V) × (Fin (r + 1) → K) => ∀ f : K[X],
    f.degree < (r + 1 : ℕ) → ∑ i, Λ i ((∑ j, C (p.2 j * G (p.1 j) i) * Xb j) * f) = Λ₀ f) ?_ ?_
  · refine Pr_le_equiv ⟨fun χ => (fun j => (χ j).2, fun j => (χ j).1), fun p j => (p.2 j, p.1 j),
      fun _ => rfl, fun _ => rfl⟩ fun χ hχ => ?_
    exact hχ
  rw [Pr_prod]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun α _ => h2 α) (Nat.cast_nonneg _)).trans ?_
  rw [← Pr_prod fun p : (Fin (r + 1) → V) × (Fin (r + 1) → K) =>
    ∀ j, ∑ i, c p.2 j i * G (p.1 j) i = 0, ← Pr_equiv (Equiv.prodComm _ _), Pr_prod]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun φ _ => h3 φ) (Nat.cast_nonneg _)).trans ?_
  simp only [prod_add, prod_const]
  rw [sum_comm, sum_div]
  refine (sum_le_sum fun J _ => ?_).trans_eq ((sum_pow_mul_eq_add_pow (1 / Fintype.card K : ℝ) δ
    (univ : Finset (Fin (r + 1)))).trans (by
      rw [card_fin]))
  rw [← Finset.sum_mul, mul_div_right_comm, card_sdiff_of_subset (subset_univ _)]
  exact mul_le_mul_of_nonneg_right (h4 J) (by positivity)

theorem direct_gen [Nonempty W] [Algebra K E] [IsScalarTower B K E] [Infinite E] (hX : IsBasis Xb)
    (hA : k + 2 * r + 1 ≤ As) (U₀ : Dom → K) (U : W → Dom → B) :
    Pr (fun χ : Fin (r + 1) → K × V => ¬ Basic E k r As U₀ U
      (fun i => ∑ j, C ((χ j).1 * G (χ j).2 i) * Xb j) (IsLagrange Xb ∨ k + 3 * r ≤ As)) ≤
      (1 / Fintype.card K + δ) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1) /
        (As - (r + 1)).choose (k + r) := by
  by_cases hL : IsLagrange Xb
  · exact rigid_common E (by positivity) hA fun T hT h => (Pr_mono fun _ =>
      (consistent_checks hT).1).trans (one_gen G δ0 hG _ _ (dim_of_lagrange hT hL h))
  refine le_trans (Pr_mono fun χ => not_imp_comm.1 fun q => basic_if E hA fun S h1 h2 => ?_)
    (union_bound (fun (l : W → E) (_ : Unit) x => ∑ i, l i * algebraMap B E (U i x))
      (fun T (χ : Fin (r + 1) → K × V) => Consistent (k + r) U₀ U
        (fun i => ∑ j, C ((χ j).1 * G (χ j).2 i) * Xb j) T)
      (fun _ _ _ hT ⟨g, a, b⟩ => ⟨g, a, fun x hx => b x (hT hx)⟩) (by positivity) hA
      fun T _ hT h => (Pr_mono fun _ => (consistent_checks hT).1).trans
        (one_gen G δ0 hG _ _ (dim_of_each hT hX h)))
  have : EachDenom E k r (fun i (_ : Unit) => U i) S := fun l => by_contra fun e => q ⟨S, h1, h2, l, e⟩
  exact ⟨this, fun h => stepCommon_large ((h.resolve_left hL).trans h1) this⟩
end PolyMultLevels
