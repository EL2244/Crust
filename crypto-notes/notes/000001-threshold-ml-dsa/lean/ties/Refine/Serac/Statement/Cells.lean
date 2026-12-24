import Refine.SeedEngine.Statement.Prime
import MoulinCores.Statement.Test
import Rust.Serac.Funs.Kits
/-! # The verdict as a sum of products

The end of Algorithm 3 in specs/serac.md. A set of bits is named by the number a whose digits are its members, and the product
of these bits of j is 1 exactly if a AND j is a. The first cell and the verdict are those of the model. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open _root_.MoulinCores (Scale firstCell Kit)

/-- The sum modulo 2 of the products that form names, on the n bits of j. -/
def Sums (n form j : ℕ) : Prop := Odd ((Finset.range (2 ^ n)).filter fun a => form.testBit a ∧ a &&& j = a).card
/-- The normal form of the function whose value at j is bit j of table. Bits from 2^n on stay. -/
def normal (n table : ℕ) : ℕ := Nat.ofBits fun a : Fin 64 => if a.val < 2 ^ n then decide (Sums n table a) else table.testBit a
/-- j₀(D) modulo 64. -/
def cellOf (d : ℕ) : ℕ := (⌈(64 * d / wideP + 2288745 / 204800 : ℚ)⌉ % 64).toNat
/-- The products whose sum is b(D): the normal form of the 33 cells from j₀(D) on. -/
def verdict (d : ℕ) : ℕ := normal 6 (Nat.ofBits fun j : Fin 64 => decide ((j.val + 64 - cellOf d) % 64 ≤ 32))

/-- **The calls.** -/
def Cells : Prop := Words64 →
  (∀ (table : U64) (n : Usize), n.val ≤ 6 → tables.normal table n ⦃ r => r.val = normal n.val table.val ⦄) ∧
  (∀ k : Usize, Scale k.val → tables.row k ⦃ r => [320, 384, 480][r.val]? = some k.val ⦄) ∧
  ∀ d : U64, kits.first_cell d ⦃ r => r.val = cellOf d.val ⦄ ∧ kits.verdict d ⦃ r => r.val = verdict d.val ⦄

/-- **A normal form gives its function back, and the verdict is the model's** at each scale: the products that it names sum to 1 on the six bits
of a kit's cell exactly if the kit passes. -/
def Verdicts : Prop :=
  (∀ n ≤ 6, ∀ table, ∀ j < 2 ^ n, Sums n (normal n table) j ↔ table.testBit j) ∧
  ∀ k (D : MoulinCores.Fp), Scale k → (cellOf D.val : ℤ) = firstCell k D % 64 ∧
    ∀ κ : Kit, Sums 6 (verdict D.val) κ.cell ↔ κ.Passes k D

end Refine.Serac
