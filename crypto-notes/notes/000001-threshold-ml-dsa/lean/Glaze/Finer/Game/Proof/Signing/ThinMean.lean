import Glaze.Finer.Game.Proof.Signing.ThinShift
-- A copy of `Glaze.Game.Proof.Signing.ThinMean` for cells of 11 bits and more signers.
/-! # The mean over matrices of a dual sum with weights of product form -/
noncomputable section
namespace Glaze.Game.Signing.Dropped
open Real Finset Common Common.Smoothing

theorem avg_weights {R σ : Type} [AddCommGroup R] [Fintype R] [DecidableEq R] [Fintype σ] [DecidableEq σ] (W : Finset σ → Finset R)
    (Jof : (Fin 6 → R) → Finset σ) (φ : (Fin 6 → R) → (Fin 6 → R) →+ R) (hrange : ∀ v h, h ∈ W (Jof v) ↔ h ∈ Set.range (φ v))
    (hmem : ∀ v k, v k ∈ W (Jof v)) (hzero : ∀ v, v ≠ 0 → Jof v ≠ univ) {c1 c2 b1 b2 : Finset σ → ℝ} {F1 F2 : Finset σ → R → ℝ}
    (p1 : ∀ J, 0 ≤ c1 J) (p2 : ∀ J, 0 ≤ c2 J) (h1 : ∀ J x, 0 ≤ F1 J x) (h2 : ∀ J x, 0 ≤ F2 J x)
    (s1 : ∀ J, c1 J * (∑ x ∈ W J, F1 J x) ^ 5 ≤ b1 J) (s2 : ∀ J, c2 J * (∑ x ∈ W J, F2 J x) ^ 6 ≤ b2 J) :
    (∑ B : Fin 5 → Fin 6 → R, ∑ v ∈ univ.erase (0 : Fin 6 → R),
        (c1 (Jof v) * ∏ l, F1 (Jof v) (φ v (B l))) * (c2 (Jof v) * ∏ k, F2 (Jof v) (v k))) / Fintype.card (Fin 5 → Fin 6 → R) ≤
      ∑ J with J ≠ univ, b2 J * (b1 J / #(W J) ^ 5) := by
  have n1 (J) : 0 ≤ c1 J * (∑ x ∈ W J, F1 J x) ^ 5 := mul_nonneg (p1 J) (pow_nonneg (sum_nonneg fun x _ => h1 J x) 5)
  have n2 (J) (v : Fin 6 → R) : 0 ≤ c2 J * ∏ k, F2 J (v k) := mul_nonneg (p2 J) (prod_nonneg fun k _ => h2 J _)
  rw [sum_comm, sum_div, ← sum_fiberwise_of_maps_to (t := {J | J ≠ univ}) (g := Jof)
    fun v hv => mem_flt.2 (hzero v (mem_erase.1 hv).1)]
  refine sum_le_sum fun J _ => ?_
  calc _ ≤ ∑ v ∈ univ.erase (0 : Fin 6 → R) with Jof v = J, (c2 J * ∏ k, F2 J (v k)) * (b1 J / #(W J) ^ 5) := sum_le_sum fun v hv => by
        obtain rfl := (mem_filter.1 hv).2
        rw [← sum_mul, ← mul_sum, mul_comm, mul_div_assoc, mul_div_assoc, avg_pow 5 fun x => F1 (Jof v) (φ v x),
          avg_hom (φ v) _ (hrange v), div_pow, ← mul_div_assoc (c1 _)]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (s1 _) (by positivity)) (n2 _ v)
    _ ≤ _ := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (s2 J)) (div_nonneg ((n1 J).trans (s1 J)) (by positivity))
        have e := prod_univ_sum (fun _ : Fin 6 => W J) fun _ x => F2 J x
        rw [prod_const, card_univ, Fintype.card_fin] at e
        rw [e, mul_sum]
        refine sum_le_sum_of_subset_of_nonneg (fun v hv => Fintype.mem_piFinset.2 fun k => ?_) fun v _ _ => n2 J v
        exact (mem_filter.1 hv).2 ▸ hmem v k

/-- The vectors `v ≠ 0` of the dual sum have a majorant that serves all allowed sets of places, with a bounded mean. -/
theorem majorant {f1 f2 : Fq → ℝ} {b1 b2 : Finset (Fin 256) → ℝ} (n1 : ∀ t, 0 ≤ f1 t) (n2 : ∀ t, 0 ≤ f2 t) {i0 i1 j0 j1 : ℕ}
    (H1 : ∀ J, Held 5 i0 i1 f1 J (b1 J)) (H2 : ∀ J, Held 6 j0 j1 f2 J (b2 J)) :
    ∃ E : Smoothing.Mat → ℝ, (∀ A, 0 ≤ E A) ∧
      (∑ A, E A) / Fintype.card Smoothing.Mat ≤ ∑ J with J ≠ univ, b2 J * (b1 J / (q ^ (256 - #J)) ^ 5) ∧
      ∀ A (D1 : Fin 5 → Finset (Fin 256)) (D2 : Fin 6 → Finset (Fin 256)), ∑ l, #(D1 l) ≤ i0 → (∀ l, #(D1 l) ≤ i1) →
        ∑ k, #(D2 k) ≤ j0 → (∀ k, #(D2 k) ≤ j1) → ∑ v ∈ univ.erase (0 : Fin 6 → Rq),
          (∏ l, ∏ i ∈ (D1 l)ᶜ, f1 (colMap v (fun k => A k l) i)) * ∏ k, ∏ i ∈ (D2 k)ᶜ, f2 (v k i) ≤ E A := by
  choose c1 F1 p1 h1 t1 s1 using H1
  choose c2 F2 p2 h2 t2 s2 using H2
  have m1 (J) (w : Fin 5 → Rq) : 0 ≤ c1 J * ∏ l, F1 J (w l) := mul_nonneg (p1 J) (prod_nonneg fun k _ => h1 J _)
  have m2 (J) (v : Fin 6 → Rq) : 0 ≤ c2 J * ∏ k, F2 J (v k) := mul_nonneg (p2 J) (prod_nonneg fun k _ => h2 J _)
  let G (B : Fin 5 → Fin 6 → Rq) : ℝ := ∑ v ∈ univ.erase (0 : Fin 6 → Rq),
    (c1 (Jof v) * ∏ l, F1 (Jof v) (colMap v (B l))) * (c2 (Jof v) * ∏ k, F2 (Jof v) (v k))
  refine ⟨fun A => G fun l k => A k l, fun A => sum_nonneg fun v _ => mul_nonneg (m1 _ _) (m2 _ _), ?_, fun A D1 D2 a0 a1 e0 e1 => ?_⟩
  · have hC : Fintype.card Smoothing.Mat = Fintype.card (Fin 5 → Fin 6 → Rq) := card_swap
    rw [sum_swap (α := Fin 6) (β := Fin 5) (γ := Rq) G, hC]
    refine (avg_weights WJ Jof colMap hrange_WJ hmem_WJ Jof_ne_univ p1 p2 h1 h2 s1 s2).trans_eq (sum_congr rfl fun J _ => ?_)
    rw [card_WJ, Nat.cast_pow]
  · exact sum_le_sum fun v _ => mul_le_mul (t1 _ D1 (fun l => colMap v fun k => A k l) a0 a1) (t2 _ D2 v e0 e1)
      (prod_nonneg fun _ _ => prod_nonneg fun _ _ => n2 _) (m1 _ _)

theorem prod_split {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] (P : Finset ((α × γ) ⊕ (β × γ)))
    {_ : DecidablePred (· ∉ P)} {_ : ∀ l, DecidablePred fun i => .inl (l, i) ∈ P} {_ : ∀ k, DecidablePred fun i => .inr (k, i) ∈ P}
    (g : (α × γ) ⊕ (β × γ) → ℝ) :
    ∏ i with i ∉ P, g i = (∏ l, ∏ i ∈ ({i | .inl (l, i) ∈ P} : Finset γ)ᶜ, g (.inl (l, i))) *
      ∏ k, ∏ i ∈ ({i | .inr (k, i) ∈ P} : Finset γ)ᶜ, g (.inr (k, i)) := by
  classical
  simp only [compl_filter, prod_filter, Fintype.prod_sum_type, Fintype.prod_prod_type]

theorem card_rows_le {α γ : Type} [Fintype α] [Fintype γ] {p : α × γ → Prop} {_ : DecidablePred p} {n : ℕ} (h : #(univ.filter p) ≤ n) :
    ∑ l, #{i | p (l, i)} ≤ n := by
  simpa only [card_filter, Fintype.sum_prod_type] using h

end Glaze.Game.Signing.Dropped
