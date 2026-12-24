import Graupel.Keygen.Quantum.Statement.Early
import MoulinUnaided.Proof.EngineWire.PartsFair
import Common.Ladder.Proof.Convolve
/-! # Values of tosses and matrices are read from uniform strings -/
noncomputable section
namespace Graupel.Keygen.Quantum.Early
open Classical Common MoulinUnaided.EngineWire Moulin.Engine
variable {β γ : Type}

/-- The law is the image of a uniform law on a finite type. -/
def Image (μ : PMF β) : Prop := ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (f : Y → β), (unif Y).map f = μ
theorem Image.map {μ : PMF β} (u : Image μ) (g : β → γ) : Image (μ.map g) :=
  let ⟨Y, a, b, f, e⟩ := u; ⟨Y, a, b, g ∘ f, by rw [← PMF.map_comp, e]⟩
theorem Image.each {μ : PMF β} (u : Image μ) (n : ℕ) : Image (each n fun _ => μ) := by
  obtain ⟨Y, a, b, f, rfl⟩ := u
  exact ⟨Fin n → Y, inferInstance, inferInstance, fun v i => f (v i), by rw [unif_pi, Ladder.each_map]⟩
theorem distM_map (p : M β) (f : β → γ) : distM 0 (f <$> p) = (distM 0 p).map f := by
  rw [← bind_pure_comp, distM_then]; rfl
theorem image_elt (d N : ℕ) : Image (distM 0 (elt d (Moulin.Engine.below N))) := by
  rw [elt, distM_map, distM_all]
  have one : Image (distM 0 (Moulin.Engine.below N)) := ⟨Fin (N - 1 + 1), inferInstance, inferInstance, fun i => i.val, rfl⟩
  exact (one.each _).map _
attribute [local irreducible] each distM elt PMF.bind PMF.map in
theorem image_matrix : Image matrix := by
  rw [matrix, distM_alike, distM_alike]
  exact ((image_elt 16 Q0).each 6).each 32
attribute [local irreducible] each matrix in
theorem flat {G : Setup} {Γ : Suite G} : Tosses.Lifted.Flat Γ.plan := by
  obtain ⟨Y, a, b, f, e⟩ := image_matrix.each 128
  refine ⟨(Coins G × Coin) × Y, inferInstance, inferInstance, Prod.fst, f ∘ Prod.snd, ext_mean fun g => ?_, ext_mean fun g => ?_⟩
  · rw [mean_map, mean_unif_prod]; simp only [mean_const]
  · rw [mean_map, mean_unif_prod]
    show _ = mean (each 128 fun _ => matrix) g
    rw [← e, mean_map]; exact mean_const _ (mean (unif Y) fun y => g (f y))
end Graupel.Keygen.Quantum.Early
