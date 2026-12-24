import AllLive.Proof.Box.KeySplit
import AllLive.Proof.Facts.Splits
/-! # The step to MLWE: the theorem -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
variable {α β : Type}

theorem avg_conv [Add α] (p p' : PMF α) (G : α → ℝ≥0∞) : avg (conv p p') G = avg p fun a => avg p' fun b => G (a + b) := by
  unfold conv
  rw [pmf_bind_eq, avg_bind']; refine congrArg _ (funext fun a => ?_)
  rw [pmf_bind_eq, avg_bind']; exact congrArg _ (funext fun b => avg_pure' _ _)
theorem pr_nonneg (p : P Prop) : 0 ≤ World.rom.Pr p := ENNReal.toReal_nonneg
theorem keys_of (hsplit : Splits) : Keys := by
  intro r C S qs B hok _ hS hh guard
  rw [looped_eq]
  refine (lazyLoop_free C qs S B guard).trans ?_
  have real : (lazyLoop C qs S (startFree S)).chance B =
      World.rom.Pr (do let a ← World.rom.matrix; (Inner.toKey C qs S).run B (a, image a.2 (← sample r.secretLaw))) := by
    refine (ENNReal.ofReal_eq_ofReal_iff (chance_nonneg _ _) (pr_nonneg _)).1 ?_
    rw [ofReal_lazyLoop]
    refine Eq.trans ?_ (ofReal_real C qs S B r.secretLaw).symm
    rw [free_split C S hS]
    refine congrArg _ (funext fun a => ?_)
    rw [hsplit r S hok hh, avg_conv]
    refine congrArg _ (funext fun s => congrArg _ (funext fun sp => ?_))
    rw [Common.image_add]
  have ideal : (keyless C qs S).chance B =
      World.rom.Pr (do let a ← World.rom.matrix; (Inner.toKey C qs S).run B (a, ← sample (unif (Vec 6 Fq)))) := by
    refine (ENNReal.ofReal_eq_ofReal_iff (chance_nonneg _ _) (pr_nonneg _)).1 ?_
    rw [ofReal_keyless]
    exact (ofReal_ideal C qs S B).symm
  have e : World.rom.mlwe r.secretLaw (fun a b => (Inner.toKey C qs S).run B (a, b)) =
      World.rom.Pr (do let a ← World.rom.matrix; (Inner.toKey C qs S).run B (a, image a.2 (← sample r.secretLaw))) -
        World.rom.Pr (do let a ← World.rom.matrix; (Inner.toKey C qs S).run B (a, ← sample (unif (Vec 6 Fq)))) := rfl
  rw [real, ideal]
  linarith [e]
theorem _root_.AllLive.Proof.keys : Keys := keys_of splits
end AllLive.Proof.Steps
