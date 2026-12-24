import Target.ShuffleLevel
import Target.ShuffleCell
import Target.Numbers
/-! The map with small cells fits. -/
namespace MlDsa.Target
open Skel Quant
open Cnt (Key)
open FinSum (card)
attribute [local irreducible] FinSum.card Problems.unifT FinSum.FinT.elems drawn binomial fromTable Dist.map

theorem card_small : card (Slot (Fin cells × Fin depth)) = card (Ball × Fin cells) * depth := by
  rw [FinSum.card_prod, FinSum.card_prod, FinSum.card_prod, FinSum.card_fin depth, Nat.mul_assoc]
/-- **From uniform tables and one list of thresholds.** -/
theorem fits_small {τ : Nat → Nat} (h : Thresholds τ) : Fits (small τ) (81 / 40) where
  law _ hg := cells_near (r := depth) (a := 63 * 2 ^ 19) (S := 63) (K := 1022) (q := 2 ^ 512 + 2 ^ 512 / 15) (c := 1 / trials)
    (β := 1 / 32 + 1 / 2 ^ 30) (ρ := 7640 / 10000) rfl rfl (by decide +kernel) h (by decide +kernel) hg
  size := by rw [card_small, card_total, card_total]; decide +kernel
end MlDsa.Target
