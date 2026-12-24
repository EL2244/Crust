import MoulinHelped.LateNames.Main
import MoulinHelped.LateNames.More.Statement
/-! # The forms from the stock signer and from lattice problems -/
namespace MoulinHelped.LateNames.Forms
open MoulinMajority
open Common Finset Real MoulinHelped.Forms MoulinHelped.Clean
theorem first_nonneg (G κ A) (n M : ℕ) : 0 ≤ World.rom.nma65 true (forgerLate G κ A) + fixedPoint n M :=
  add_nonneg (nma_eq _ ▸ KeyOnly.nma_nonneg _) (by unfold fixedPoint; positivity)
theorem fromStock : UnforgeableFromStockSigner := fun G A n M P h t L pre S l₁ l₂ => (unforgeable G A n M P h t).trans (add_le_add (add_le_add le_rfl
  (loss_mono (first_nonneg G · A n M) fun _ => add_le_add (((LowBits.Main.keyOnly .rom true Stock.key L _).trans_le
    ((LowBits.Main.forStockKeys L l₁ l₂).1 pre S (2 ^ 38) _).1).trans (add_le_add le_rfl LowBits.Main.total)) le_rfl)) le_rfl)
theorem fromLattices : UnforgeableFromLattices := fun G A n M P h t => (unforgeable G A n M P h t).trans (add_le_add (add_le_add le_rfl
  (loss_mono (first_nonneg G · A n M) fun _ => add_le_add
    ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl)) le_rfl)
theorem fromLatticesQuantum : UnforgeableFromLatticesQuantum := fun G A n d h M P ok s c a m t =>
  (unforgeable_quantum G A n d h M P ok s c a m t).trans (add_le_add (add_le_add le_rfl
    (loss_mono (fun _ => add_nonneg (nma_eq _ ▸ KeyOnly.nma_nonneg _) (sq_nonneg _)) fun _ => add_le_add
      ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl)) le_rfl)
end MoulinHelped.LateNames.Forms
