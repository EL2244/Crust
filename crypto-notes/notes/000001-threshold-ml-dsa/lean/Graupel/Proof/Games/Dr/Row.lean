import Common.Tools.Mean
open Common

noncomputable section
namespace Graupel.Proof.Games.Stream
open Classical Finset Function
open scoped ENNReal

variable {α β γ ι κ : Type}

namespace Row

theorem mean_unif_fst [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (E : α ≃ β × γ) (h : β → ℝ≥0∞) : mean (unif α) (fun a => h (E a).1) = mean (unif β) h := by
  rw [mean_unif_congr E (fun p => h p.1), mean_unif_prod]
  simp only [mean_const]

theorem mean_unif_restrict [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (B : Type) [Fintype B]
    [Nonempty B] (e : κ → ι) (he : Injective e) (h : (κ → B) → ℝ≥0∞) :
    mean (unif (ι → B)) (fun v => h (fun k => v (e k))) = mean (unif (κ → B)) h := by
  let E : (ι → B) ≃ (κ → B) × ({i // ¬ i ∈ Set.range e} → B) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) (fun _ => B)).trans
      (Equiv.prodCongr (Equiv.piCongrLeft' (fun _ => B) (Equiv.ofInjective e he).symm) (Equiv.refl _))
  have hE : ∀ v, (E v).1 = fun k => v (e k) := by
    intro v; funext k
    simp only [E, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Equiv.piCongrLeft'_apply,
      Equiv.symm_symm, Equiv.piEquivPiSubtypeProd_apply, Equiv.ofInjective_apply]
  rw [← mean_unif_fst E h]
  simp only [hE]

end Row

end Graupel.Proof.Games.Stream
