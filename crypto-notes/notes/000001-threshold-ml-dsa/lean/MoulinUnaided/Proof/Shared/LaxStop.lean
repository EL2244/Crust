import MoulinUnaided.Proof.Shared.LaxPlan
import MoulinUnaided.Proof.Shared.RunStop
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Lax
open Classical Finset
open scoped ENNReal
open Moulin.Engine.Maj (cleaned Unfair)
variable {G : Setup} {F : Face G} {α β : Type} {H : Bytes → Out} {U : Upper F} {clean : U.σ → U.σ}

theorem mean_le_of_cleaned {p q : M (β × U.σ)} (h : cleaned H clean p = cleaned H clean q) {g g' : β × U.σ → ℝ≥0∞}
    (hg : ∀ b b' t t', b = b' → clean t = clean t' → g (b, t) ≤ g' (b', t')) : mean (distM H p) g ≤ mean (distM H q) g' := by
  let top (r : β × U.σ) : ℝ≥0∞ := ⨆ t, ⨆ _ : clean t = r.2, g (r.1, t)
  calc _ ≤ mean (cleaned H clean p) top := by
        rw [cleaned, Moulin.Base.mean_map]
        exact Moulin.Base.mean_mono _ fun r _ => le_iSup₂_of_le (f := fun t (_ : clean t = clean r.2) => g (r.1, t)) r.2 rfl le_rfl
    _ ≤ _ := by
      rw [h, cleaned, Moulin.Base.mean_map]
      exact Moulin.Base.mean_mono _ fun r _ => iSup₂_le fun t ht => hg _ _ _ _ rfl ht
theorem alike_of_unfair {takes lay} {event : α → U.σ → Prop} (hU : Unfair H U clean takes lay)
    (he : ∀ f w, event f (clean w) ↔ event f w)
    (hc : ∀ r v v' w, cleaned H clean ((F.box none (.toss r v)).serve U.answer w) =
      cleaned H clean ((F.box none (.toss r v')).serve U.answer (clean w))) :
    Alike H event fun u u' => clean u = clean u' where
  refl _ := rfl
  event f u u' hu h := (he f u').1 (hu ▸ (he f u).2 h)
  outer x hx u u' hu g g' hg := by
    erw [lawU_base, lawU_base]
    exact mean_le_of_cleaned (by rw [hU.outer x u hx, hU.outer x u' hx, hu]) hg
  enter v e u u' hu g g' hg := by
    erw [lawU_enter, lawU_enter]
    exact mean_le_of_cleaned (by rw [hU.enter v e u, hU.enter v e u', hu]) hg
  toss r v v' u u' hu g g' hg := by
    rw [lawU_inTop, lawU_inTop]
    exact mean_le_of_cleaned (by rw [hc r v v u, hc r v' v u', hu]) hg
theorem stops (hS : Soundness) (hK : Kernels) (hR : Rows) (hT : Tails) : Stops :=
  fun _ _ _ _ _ _ 𝒜 _ _ ⟨hν, hG, hρ, _, _, hU, he, hc⟩ => stops_core hS hK hR hT hν hG hρ (alike_of_unfair hU he hc) 𝒜
end MoulinUnaided.Engine.Shared.Lax
