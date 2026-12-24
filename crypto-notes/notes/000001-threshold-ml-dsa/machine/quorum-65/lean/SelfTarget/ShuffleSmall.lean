import SelfTarget.ShuffleLevel
import SelfTarget.ShuffleCell
import SelfTarget.ShuffleCount
/-! The map with small cells fits. -/
namespace Threshold.Target
open Skel Quant
open Cnt (Key)
open MM (card)
attribute [local irreducible] MM.card E2E.unifT MM.FinT.elems drawn binomial fromTable Dist.map

theorem card_cells : card (Ball × Fin cells) = Sm.W.cF 256 49 * 2 ^ 49 * 2 ^ 135 := by
  rw [MM.card_prod, MM.card_fin, Ct.card_eq 256 49 first, ← Sm.W.cF_eq, cells]
theorem card_small : card (Slot (Fin cells × Fin depth)) = card (Ball × Fin cells) * depth := by
  rw [MM.card_prod, MM.card_prod, MM.card_prod, MM.card_fin depth, Nat.mul_assoc]
/-- **From uniform tables and one list of thresholds.** -/
theorem fits_small {τ : Nat → Nat} (h : Thresholds τ) : Fits (small τ) (51 / 40) where
  law _ hg := cells_near (r := depth) (a := 63 * 2 ^ 18) (S := 63) (K := 766) (q := 2 ^ 384 + 2 ^ 384 / 25) (c := 1 / trials)
    (β := 1 / 32 + 1 / 2 ^ 30) (ρ := 9094 / 10000) card_key' card_cells (by decide +kernel) h (by decide +kernel) hg
  size := by rw [card_small, card_cells, card_key']; decide +kernel
end Threshold.Target
