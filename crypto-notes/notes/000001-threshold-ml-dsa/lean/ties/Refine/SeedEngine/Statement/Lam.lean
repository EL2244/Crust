import Refine.SeedEngine.Statement.Galois
import Refine.SeedEngine.Statement.Wide
import Rust.SeedEngineRings.Funs
/-! # The calls on the check ring modulo 2^n, and products of points in the Galois ring -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Finset
open Refine.Mldsa (Gives read)

/-- The element whose coefficients are the 256 values of n bits in these bytes. -/
def lamOf (n : ℕ) (b : Common.Bytes) : Lam n := along (genL n) 256 ((split n 256 (number b))[·]!)
/-- z holds the images of 1, z, ..., z^(m - 1). -/
def ArePowersL (m n : ℕ) (z : List lam.Lam) : Prop := z.length = m ∧ ∀ c (h : c < z.length), IsL n z[c] (zetaL m n ^ c)
/-- The 256 points from lane a on, of m planes with count lanes each, as the coefficients of one element. -/
def packL (m n count : ℕ) (l : List U64) (a : ℕ) : Lam n :=
  ∑ i ∈ range 256 with a + i < count, genL n ^ i * intoL m n (laneG m n count l (a + i))

/-- **Elements of the check ring**, for each width n from 1 to 63. Each result has all words under 2^n. -/
def InLam : Prop := Words64 → ∀ n : Usize, 1 ≤ n.val → n.val < 64 → IsL n.val lam.Lam.ZERO 0 ∧
  (∀ a b : lam.Lam, lam.Lam.plus a b n ⦃ r => IsL n.val r (elL _ a + elL _ b) ⦄ ∧ lam.Lam.minus a b n ⦃ r => IsL n.val r (elL _ a - elL _ b) ⦄ ∧
    lam.Lam.times a b n ⦃ r => IsL n.val r (elL _ a * elL _ b) ⦄) ∧
  (n.val ≤ 56 → ∀ st t j, Gives st t j →
    lam.Lam.draw st n ⦃ r st' => IsL n.val r (lamOf _ (read t j (32 * n.val))) ∧ Gives st' t (j + 32 * n.val) ⦄) ∧
  ∀ e m, IsSmall e m → lam.Lam.powers e n ⦃ z => ArePowersL m n.val z.val ⦄ ∧ ∀ z : Slice lam.Lam, ArePowersL m n.val z.val →
    (∀ a, lam.Lam.embed z a n ⦃ r => IsL n.val r (intoL m _ (elG m _ a)) ⦄) ∧
    ∀ (planes : Slice U64) (count a : Usize), planes.val.length = m * count.val → a.val ≤ count.val →
      lam.Lam.pack z planes count a n ⦃ r => IsL n.val r (packL m _ count.val planes.val a.val) ⦄

/-- The bits of the words on which products for the width n run. -/
def wordBits (n : ℕ) : ℕ := if n ≤ 32 then 32 else 64

/-- **Products of points** hold for each width w up to that of the words, and so for w = n if n is at most 64. A star takes p polynomials
of s and runs of p polynomials of x, and its words are fixed whole. -/
def Products : Prop := Words64 → ∀ e m, IsSmall e m → ∀ n : Usize,
  (∀ (out x y : Slice U64) count, out.val.length = m * count → x.val.length = m * count → y.val.length = m * count →
    lam.add_product e out x y n ⦃ r => r.val.length = m * count ∧ ∀ w ≤ wordBits n.val, ∀ i < count,
      laneG m w count r.val i = laneG m w count out.val i + laneG m w count x.val i * laneG m w count y.val i ⦄) ∧
  ∀ (x s : Slice U64) p count, 1 ≤ p → 256 ∣ count → s.val.length = m * (256 * p) → x.val.length = m * (p * count) →
    lam.star e x s n ⦃ r => r.val.length = m * count ∧ Under (wordBits n.val) r.val ∧ ∀ w ≤ wordBits n.val, ∀ i < count,
      laneG m w count r.val i = starAt p (laneG m w (p * count) x.val) (laneG m w (256 * p) s.val) (i / 256) (i % 256) ⦄

end Refine.SeedEngine
