import GyreHelped.Proof.Layer.Fill
/-! # Uniform vectors: sums, shifts and one coordinate drawn anew -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open scoped ENNReal
variable {ι : Type} [Fintype ι] {Γ : Type} [Fintype Γ]

/-- One coordinate of a uniform vector may be drawn anew. -/
theorem mean_unif_update [Nonempty Γ] (j : ι) (F : (ι → Γ) → ℝ≥0∞) :
    mean (unif (ι → Γ)) F = mean (unif Γ) fun u => mean (unif (ι → Γ)) fun p => F (update p j u) := by
  let e : Γ × (ι → Γ) ≃ Γ × (ι → Γ) := ⟨fun c => (c.2 j, update c.2 j c.1), fun c => (c.2 j, update c.2 j c.1),
    fun c => by simp, fun c => by simp⟩
  refine .symm ((mean_unif_prod fun c : Γ × (ι → Γ) => F (e c).2).symm.trans ?_)
  rw [mean_unif_equiv e fun c => F c.2, mean_unif_prod]
  dsimp only
  exact mean_const _ _
/-- One coordinate of a uniform vector is uniform. -/
theorem unif_map_apply [Nonempty Γ] (j : ι) : (unif (ι → Γ)).map (· j) = unif Γ :=
  ext_mean fun F => by rw [mean_map, mean_unif_update j]; simp

variable [AddCommGroup Γ]
/-- A known value plus a nonempty sum of uniform values is uniform. -/
theorem unif_map_add_sum {P : Finset ι} (hP : P.Nonempty) (a : Γ) :
    (unif (ι → Γ)).map (fun G => a + ∑ i ∈ P, G i) = unif Γ := by
  obtain ⟨j, hj⟩ := hP
  let φ : (ι → Γ) →+ Γ := .mk' (fun G => ∑ i ∈ P, G i) fun G G' => by simp only [Pi.add_apply, sum_add_distrib]
  have onto : Surjective φ := fun y => ⟨Pi.single j y, by simp [φ, Pi.single_apply, hj]⟩
  rw [← unif_map_add a, ← map_unif_onto φ onto, PMF.map_comp]
  rfl
/-- A uniform value moved by a known one is uniform, in the form of means. -/
theorem mean_unif_add (a : Γ) (F : Γ → ℝ≥0∞) : mean (unif Γ) (fun u => F (u + a)) = mean (unif Γ) F :=
  mean_unif_equiv (Equiv.addRight a) F
theorem mean_unif_sub (a : Γ) (F : Γ → ℝ≥0∞) : mean (unif Γ) (fun u => F (u - a)) = mean (unif Γ) F :=
  mean_unif_equiv (Equiv.subRight a) F

end GyreHelped.Layer
