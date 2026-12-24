import LowerBounds.Votes.Proof.Cert.Hops
/-! Under closed knowledge a call seldom hits an open secret. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

variable {Ω Party S X Pub : Type} [Fintype Ω] {m : ℕ}

namespace World
variable (W : World Ω Party S X Pub m)

def cellM (K : Finset Ω) (ms : List (Fin m × X)) : Finset Ω :=
  K.filter fun ω => ∀ q ∈ ms, W.x q.1 ω ≠ q.2

theorem mem_cellM {K : Finset Ω} {ms : List (Fin m × X)} {ω : Ω} :
    ω ∈ W.cellM K ms ↔ ω ∈ K ∧ ∀ q ∈ ms, W.x q.1 ω ≠ q.2 := by
  unfold cellM; simp

theorem mass_nonneg (E : Finset Ω) : 0 ≤ W.mass E := sum_nonneg fun ω _ => W.w_nonneg ω

theorem mass_mono {E E' : Finset Ω} (h : E' ⊆ E) : W.mass E' ≤ W.mass E :=
  sum_le_sum_of_subset_of_nonneg h fun ω _ _ => W.w_nonneg ω

theorem mass_union_le (A B : Finset Ω) : W.mass (A ∪ B) ≤ W.mass A + W.mass B := by
  unfold mass
  have := sum_union_inter (s₁ := A) (s₂ := B) (f := W.w)
  have h0 : 0 ≤ ∑ ω ∈ A ∩ B, W.w ω := sum_nonneg fun ω _ => W.w_nonneg ω
  linarith

theorem mass_exists_le (K : Finset Ω) (ms : List (Fin m × X)) :
    W.mass (K.filter fun ω => ∃ q ∈ ms, W.x q.1 ω = q.2) ≤
      (ms.map fun q => W.mass (K.filter fun ω => W.x q.1 ω = q.2)).sum := by
  induction ms with
  | nil => simp [mass]
  | cons q0 ms ih =>
    have e : (K.filter fun ω => ∃ q ∈ q0 :: ms, W.x q.1 ω = q.2) =
        (K.filter fun ω => W.x q0.1 ω = q0.2) ∪ (K.filter fun ω => ∃ q ∈ ms, W.x q.1 ω = q.2) := by
      ext ω; simp only [mem_filter, mem_union, List.mem_cons, or_and_right, exists_or, exists_eq_left]; tauto
    rw [e, List.map_cons, List.sum_cons]
    exact (W.mass_union_le _ _).trans (by linarith)

theorem closed_le {θ : ℝ} (hθ : 0 ≤ θ) {K : Finset Ω} (hK : W.Closed θ K) {a : Fin m}
    (ha : ¬ W.Det K a) (v : X) : W.mass (K.filter fun ω => W.x a ω = v) ≤ θ * W.mass K := by
  by_contra hlt
  push Not at hlt
  apply hK (a, v)
  refine ⟨ha, ?_, hlt.le⟩
  by_contra hne
  push Not at hne
  have : (K.filter fun ω => W.x a ω = v) = ∅ := filter_eq_empty_iff.2 fun ω hω => hne ω hω
  have h0 : W.mass (∅ : Finset Ω) = 0 := by simp [mass]
  rw [this, h0] at hlt
  have := mul_nonneg hθ (W.mass_nonneg K)
  linarith

theorem cellM_ge {θ : ℝ} (hθ : 0 ≤ θ) {K : Finset Ω} (hK : W.Closed θ K) (ms : List (Fin m × X))
    (hC : (W.cellM K ms).Nonempty) : (1 - ms.length * θ) * W.mass K ≤ W.mass (W.cellM K ms) := by
  have hsplit : W.mass K = W.mass (W.cellM K ms) + W.mass (K.filter fun ω => ∃ q ∈ ms, W.x q.1 ω = q.2) := by
    unfold mass cellM
    rw [← sum_filter_add_sum_filter_not K (fun ω => ∀ q ∈ ms, W.x q.1 ω ≠ q.2)]
    congr 1
    apply sum_congr _ (fun _ _ => rfl)
    ext ω; simp
  have hterm : ∀ q ∈ ms, W.mass (K.filter fun ω => W.x q.1 ω = q.2) ≤ θ * W.mass K := by
    intro q hq
    by_cases hd : W.Det K q.1
    · obtain ⟨ω0, hω0⟩ := hC
      simp only [cellM, mem_filter] at hω0
      have : (K.filter fun ω => W.x q.1 ω = q.2) = ∅ := by
        apply filter_eq_empty_iff.2
        intro ω hω he
        exact hω0.2 q hq (by rw [hd ω0 hω0.1 ω hω, he])
      rw [this]; simp [mass]; exact mul_nonneg hθ (W.mass_nonneg K)
    · exact W.closed_le hθ hK hd q.2
  have hsum : (ms.map fun q => W.mass (K.filter fun ω => W.x q.1 ω = q.2)).sum ≤ ms.length * (θ * W.mass K) := by
    have := List.sum_le_card_nsmul (ms.map fun q => W.mass (K.filter fun ω => W.x q.1 ω = q.2))
      (θ * W.mass K) (by intro y hy; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy; exact hterm q hq)
    simpa [List.length_map, nsmul_eq_mul] using this
  have := W.mass_exists_le K ms
  nlinarith

theorem light_step {θ : ℝ} (hθ : 0 ≤ θ) {Q : ℕ} (hQ : Q * θ < 1) {K : Finset Ω} (hK : W.Closed θ K)
    {a : Fin m} (ha : ¬ W.Det K a) (v : X) (ms : List (Fin m × X)) (hms : ms.length ≤ Q) :
    W.mass ((W.cellM K ms).filter fun ω => W.x a ω = v) ≤ θ / (1 - Q * θ) * W.mass (W.cellM K ms) := by
  have hpos : 0 < 1 - Q * θ := by linarith
  rcases (W.cellM K ms).eq_empty_or_nonempty with he | hne
  · rw [he]; simp [mass]
  have h1 := W.cellM_ge hθ hK ms hne
  have h2 := W.closed_le hθ hK ha v
  have h3 : W.mass ((W.cellM K ms).filter fun ω => W.x a ω = v) ≤ W.mass (K.filter fun ω => W.x a ω = v) :=
    W.mass_mono (filter_subset_filter _ (filter_subset _ _))
  have hl : (ms.length : ℝ) ≤ Q := by exact_mod_cast hms
  have h4 : (1 - Q * θ) * W.mass K ≤ W.mass (W.cellM K ms) := by
    refine le_trans ?_ h1
    have hp : 0 ≤ ((Q:ℝ) - ms.length) * θ * W.mass K :=
      mul_nonneg (mul_nonneg (by linarith) hθ) (W.mass_nonneg K)
    nlinarith [hp]
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  have := W.mass_nonneg K
  nlinarith

end World

omit [Fintype Ω] in
theorem sum_le_of_fibres {β : Type} [DecidableEq β] (C : Finset Ω) (κ : Ω → β) (f g : Ω → ℝ)
    (h : ∀ ω ∈ C, ∑ ω' ∈ C.filter (fun ω' => κ ω' = κ ω), f ω' ≤ ∑ ω' ∈ C.filter (fun ω' => κ ω' = κ ω), g ω') :
    ∑ ω ∈ C, f ω ≤ ∑ ω ∈ C, g ω := by
  rw [← sum_fiberwise_of_maps_to (t := C.image κ) (g := κ) (fun i hi => mem_image_of_mem κ hi) f,
    ← sum_fiberwise_of_maps_to (t := C.image κ) (g := κ) (fun i hi => mem_image_of_mem κ hi) g]
  apply sum_le_sum
  intro j hj
  obtain ⟨ω, hω, rfl⟩ := mem_image.1 hj
  exact h ω hω

end
end LowerBounds.Votes.Cert
