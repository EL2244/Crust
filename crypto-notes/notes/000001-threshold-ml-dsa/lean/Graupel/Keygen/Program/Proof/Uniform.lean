import Common.Tools.Product
/-! # Uniform functions read at distinct places -/
noncomputable section
namespace Graupel.Keygen.Program.Laws
open Classical Finset Function Common
open Subgaussian (pi_apply pi_map pi_sigma pi_eq_each)
open scoped ENNReal
variable {ι κ α β γ : Type} [Fintype ι] [Fintype κ] [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [DecidableEq ι] [DecidableEq κ]

/-- Two uniform functions are one uniform function on the sum of their index types. -/
theorem mean_join (φ : (ι → β) → (κ → β) → ℝ≥0∞) : (mean (unif (ι → β)) fun a => mean (unif (κ → β)) fun b => φ a b) =
    mean (unif (ι ⊕ κ → β)) fun x => φ (x ∘ .inl) (x ∘ .inr) :=
  (mean_unif_prod fun y => φ y.1 y.2).symm.trans (mean_unif_congr (Equiv.sumArrowEquivProdArrow ι κ β) _).symm
/-- A uniform function read along an injective map is uniform. -/
theorem mean_read {f : ι → κ} (h : Injective f) (φ : (ι → β) → ℝ≥0∞) :
    mean (unif (ι → β)) φ = mean (unif (κ → β)) fun x => φ (x ∘ f) := by
  let e := (Equiv.sumCongr (Equiv.ofInjective f h) (.refl _)).trans (Equiv.Set.sumCompl (Set.range f))
  rw [← mean_unif_congr (e.arrowCongr (.refl β)), ← mean_congr _ fun a _ => mean_const (unif (↥(Set.range f)ᶜ → β)) (φ a), mean_join]
  exact mean_congr _ fun x _ => congrArg φ (funext fun i => congrArg x (e.symm_apply_apply (.inl i)).symm)
theorem unif_eq_pi : unif (ι → β) = Subgaussian.pi fun _ => unif β := by
  ext x
  simp [pi_apply, ENNReal.inv_pow]
/-- Values that read their own places of a uniform function are independent. -/
theorem each_eq {m : ℕ} {n : Fin m → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {G : ∀ i, (n i → β) → γ} {P : Fin m → PMF γ}
    (h : ∀ i, P i = (unif (n i → β)).map (G i)) : each m P = (unif ((Σ i, n i) → β)).map fun x i => G i fun j => x ⟨i, j⟩ := by
  simp only [← pi_eq_each, funext h, pi_map, unif_eq_pi]
  rw [pi_sigma, PMF.map_comp]
  rfl
/-- Two maps that take the same values equally often give one law. -/
theorem same_counts {f : α → γ} {g : β → γ} (h : univ.val.map f = univ.val.map g) : (unif α).map f = (unif β).map g :=
  ext_mean fun φ => by
    have c : Fintype.card α = Fintype.card β := by simpa using congrArg Multiset.card h
    have s : ∑ a, φ (f a) = ∑ b, φ (g b) := by simpa [Multiset.map_map] using congrArg (fun l => (l.map φ).sum) h
    rw [mean_map, mean_map, mean_unif, mean_unif, c, s]
end Graupel.Keygen.Program.Laws
