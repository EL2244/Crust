import SelfTarget.ShuffleLevel
import SelfTarget.ShuffleCell
import SelfTarget.ShuffleCount
/-! The map with small cells fits. -/
namespace Threshold.Target
open Skel Quant
open Cnt (Key)
open MM (card)
attribute [local irreducible] MM.card E2E.unifT MM.FinT.elems drawn binomial fromTable Dist.map

theorem card_cells : card (Ball × Fin cells) = Sm.W.cF 256 60 * 2 ^ 60 * 2 ^ 231 := by
  rw [MM.card_prod, MM.card_fin, Ct.card_eq 256 60 first, ← Sm.W.cF_eq, cells]
theorem card_small : card (Slot (Fin cells × Fin depth)) = card (Ball × Fin cells) * depth := by
  rw [MM.card_prod, MM.card_prod, MM.card_prod, MM.card_fin depth, Nat.mul_assoc]
/-- **From uniform tables and one list of thresholds.** -/
theorem fits_small {τ : Nat → Nat} (h : Thresholds τ) : Fits (small τ) (81 / 40) where
  law _ hg := cells_near (r := depth) (a := 63 * 2 ^ 19) (S := 63) (K := 1022) (q := 2 ^ 512 + 2 ^ 512 / 15) (c := 1 / trials)
    (β := 1 / 32 + 1 / 2 ^ 30) (ρ := 7640 / 10000) card_key' card_cells (by decide +kernel) h (by decide +kernel) hg
  size := by rw [card_small, card_cells, card_key']; decide +kernel
end Threshold.Target
