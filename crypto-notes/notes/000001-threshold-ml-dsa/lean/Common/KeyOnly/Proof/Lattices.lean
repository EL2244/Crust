import Common.KeyOnly.Statement.Lattices
import Common.KeyOnly.Proof.Stock
import Common.Ladder.Proof.Counts
/-! # The endings in lattice problems -/
namespace Common.KeyOnly
open Ladder
theorem Ending.bounds {B : KeyOnly .rom} {χ e} (h : Ending B χ e) : World.rom.nma true χ 55 B ≤ e := by
  cases h with
  | own => exact (keyOnlyForgery _ _ _ _ _).1 worlds.1.1
  | sum ν => exact ((keyOnlyForgery _ _ _ _ _).1 worlds.1.1).trans_eq (by rw [mlwe_conv])
  | gaussian a1 a2 u h1 h2 => exact (gaussianKey _ a1 a2 u true 55 B worlds.1.1 h1 h2).1
theorem toLattices : ToLattices := fun F C χ good stages κ y e A v N w hs hc hκ hr hε hl hN hv hy he h =>
  ordinary F C χ good stages κ y A v N w hs hc hκ hr hε hl hN hv hy
    (le_trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left he.bounds _) _) hκ) h)
end Common.KeyOnly
