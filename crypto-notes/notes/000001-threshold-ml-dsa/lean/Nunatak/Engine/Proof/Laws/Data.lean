import Nunatak.Engine.Proof.Laws.View
import Nunatak.Engine.Proof.Laws.CoordLaws
import Nunatak.Engine.Proof.Laws.Parts
/-! # The dealt halves and halves seen are uniform on their shapes, for a fixed part -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local Slot Dealt)

variable {F : Field₂} {M : EtaMac}

namespace Setting
variable (S : Setting F M)

/-- The shapes of the view, read by places: zero at the places that the view does not read. -/
theorem shape_place (x : ((s : Side) → Halves s) × (Fin S.total → Opening .commit)) :
    S.placeEquiv (S.shapeDealt x.1, fun o => S.shapeOpening o.val (x.2 o)) =
      fun p => if p ∈ Set.range S.placeOf then S.placeEquiv x p else 0 := by
  funext p
  by_cases hK : S.Kept p
  · rw [if_pos ((S.mem_range_placeOf p).2 hK)]
    rcases p with ⟨s, k, c, l⟩ | ⟨o, k, c⟩
    · show S.shapeDealt x.1 s k c l = x.1 s k c l; exact if_pos hK
    · show S.shapeOpening o.val (x.2 o) k c = x.2 o k c; exact if_pos hK
  · rw [if_neg (fun h => hK ((S.mem_range_placeOf p).1 h))]
    rcases p with ⟨s, k, c, l⟩ | ⟨o, k, c⟩
    · show S.shapeDealt x.1 s k c l = 0; exact if_neg hK
    · show S.shapeOpening o.val (x.2 o) k c = 0; exact if_neg hK

/-- **For a fixed part, the dealt halves and halves seen are uniform on their shapes.** -/
theorem data_law (hB : Facts.Bridge) (hC : Facts.Causal) (hSp : Facts.Split) (hM : Facts.Mod)
    (e : ZMod (8 * q) ≃ Fin q × Fin 8) (he : ∀ x, ((e x).1 : ℕ) = Facts.lowOf 8 x ∧ ((e x).2 : ℕ) = Facts.topOf 8 x)
    (f : Free) (t : List (Opening .commit)) :
    (unif Drawn).map (fun r => (S.viewDealt (build e 0 f r : Hidden M), S.halves (build e 0 f r) t)) =
      (unif (((s : Side) → Halves s) × (Fin S.total → Opening .commit))).map
        fun x => (S.shapeDealt x.1, fun o => S.shapeOpening o.val (x.2 o)) := by
  let Φ : Drawn → S.Place → Bit := fun r => S.placeEquiv (S.viewDealt (build e 0 f r : Hidden M), S.halves (build e 0 f r) t)
  have hz : ∀ r p, p ∉ Set.range S.placeOf → Φ r p = 0 := fun r p hp =>
    S.view_zero _ t p fun hK => hp ((S.mem_range_placeOf p).2 hK)
  have hu : (unif Drawn).map (fun r => Φ r ∘ S.placeOf) = unif (S.Index → Bit) := by
    have e1 : (fun r => Φ r ∘ S.placeOf) = fun r : Drawn =>
        Sum.elim (fun i => S.nonceView e f t i.1 (r.1 i.1.val) i.2) (fun i => S.commitView e f t r.1 i.1 (r.2 i.1.val) i.2) :=
      funext fun r => S.view_placeOf hB hC e f r t
    rw [e1]
    refine Eq.trans ?_ ((unif_map_stages (fun kc : Fin cap × Fin 1280 => kc.1.val < S.rq.plan.fresh)
      (fun ac : Fin cap × Fin 1536 => ac.1.val < S.rq.plan.attempts.length) (S.nonceView e f t) (S.commitView e f t)
      (S.nonceView_unif hSp e he f t) (fun r₁ ac => S.commitView_unif hSp hM e f t r₁ ac)).trans (unif_inst _ _ _ _))
    rfl
  have hΦ := unif_map_zeroOut Φ S.placeOf S.placeOf_injective hz hu
  have hL : (fun r : Drawn => (S.viewDealt (build e 0 f r : Hidden M), S.halves (build e 0 f r) t)) = S.placeEquiv.symm ∘ Φ := by
    funext r; simp [Φ]
  have hR : (fun x : ((s : Side) → Halves s) × (Fin S.total → Opening .commit) =>
      (S.shapeDealt x.1, fun o => S.shapeOpening o.val (x.2 o))) =
      S.placeEquiv.symm ∘ (fun g p => if p ∈ Set.range S.placeOf then g p else 0) ∘ S.placeEquiv := by
    funext x
    simp only [Function.comp_apply]
    rw [← S.shape_place x, Equiv.symm_apply_apply]
  rw [hL, hR, ← PMF.map_comp, hΦ, ← PMF.map_comp, ← PMF.map_comp, unif_map_equiv]
end Setting
end Nunatak.Engine.Laws
