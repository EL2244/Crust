import Aggregate.Circuit.Statement.MessageRows
import Aggregate.Unregistered.Statement.Key.Wide
/-! # The link's sides on lane 31, and the points and weights of links 0, 1 and 2

This module belongs to the inner verifier for unregistered keys (section 5 of specs/unregistered-keys.md, the link and the
links on O1). It defines the planes of lane 31, their plane roots on sides 2 and 3 of the link, and the link rows LA
as integers. It states that the L factors of such a row multiply to a power with exponent LA, and that the points and
weights of links 0, 1 and 2 read the intended words of a slot. A table `z` gives word `z j a` at number `a` of slot
`j`. `ext n f x` is the multilinear extension at the point `x` of the first 2^n entries of `f`, and `el` reads a bit
as 0 or 1 in the ring. -/
open Aggregate.Circuit.Rounds.Circ.Slot.Each

open Aggregate.Circuit.Compact Finset

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds.Circ.Slot.Each (el eqN ext)

/-- The plane t + 128 y of lane 31 that holds bit `e` of the coefficients 64 h to 64 h + 63 of column `p` of the matrix A
in the transform domain for p < 5, and of t1 otherwise. It is h + 4 e + 128 p for p < 4 and 96 + e + 128 h for p = 4;
for larger `p` it is 92 + e + 128 h if e < 4, else 115 + e + 128 h. These are the planes of the L factors of link row
m = 28 + 4 p + h. -/
def lanePlane (p h e : ℕ) : ℕ :=
  if p < 4 then h + 4 * e + 128 * p else if p = 4 then 96 + e + 128 * h
  else if e < 4 then 92 + e + 128 * h else 115 + e + 128 * h
/-- The number of bit planes of a coefficient in column `p`. It is 23 for p < 5 (the matrix A) and 10 otherwise (t1). -/
def lanePlanes (p : ℕ) : ℕ := if p < 5 then 23 else 10

/-- Bit `u` of slot `j`'s word at lane 31, block k + 8 y and step t. Here y = pa div 128 and t = pa mod 128, so that pa =
t + 128 y. -/
def laneBit (z : ℕ → ℕ → W) (j k pa u : ℕ) : Bool := (z j (wordAt (lane31 k (pa / 128) (pa % 128)))).getLsbD u

/-- The plane root PL on sides 2 and 3 of the link, for the plane `pa` and the bit `u`. It is the product of the bases `Ga
(8 * j + k)` over the slots j < 2^n and k < 8 for which `laneBit z j k pa u` is set. -/
def planeRoot {G : Type} [CommMonoid G] (n : ℕ) (Ga : ℕ → G) (z : ℕ → ℕ → W) (pa u : ℕ) : G :=
  ∏ j ∈ range (2 ^ n), ∏ k ∈ range 8, if laneBit z j k pa u then Ga (8 * j + k) else 1

/-- The link row LA[p][u] as a natural number, with no modular reduction. It sums `ea (8 * j + k)` times a coefficient of
slot `j` over the slots 16 <= j < 2^n and k < 6. The coefficient is `aCoef (z j) k p u` (coefficient `u` of entry (k,
p) of A) for p < 5, and `t1Coef (z j) k u` (coefficient `u` of t1[k]) otherwise. -/
def laRow (n : ℕ) (ea : ℕ → ℕ) (z : ℕ → ℕ → W) (p u : ℕ) : ℕ :=
  ∑ j ∈ Ico 16 (2 ^ n), ∑ k ∈ range 6, ea (8 * j + k) * if p < 5 then aCoef (z j) k p u else t1Coef (z j) k u

/-- The L factors of a link row on lane 31 multiply to `g` raised to the row's value. Take any element `g` of a
commutative monoid, any table `z`, and exponents `ea` with `ea (8 * j + k)` zero on the spare slots j < 16 (for k < 8)
and at k = 6 and 7 on all slots. Let p < 6, h < 4 and u < 64, and let the bases be g^(ea x). Then the product over e <
`lanePlanes p` of the plane root at plane `lanePlane p h e` and bit `u`, raised to 2^e, equals `g` to the power `laRow
n ea z p (64 * h + u)`. If moreover every `ea x` is under 2^23 and n <= 10, that value of `laRow` is under 2^59. -/
def SideRows : Prop :=
  ∀ (G : Type) [CommMonoid G] (g : G) (n : ℕ) (ea : ℕ → ℕ) (z : ℕ → ℕ → W),
    (∀ j k, k < 8 → j < 16 ∨ 6 ≤ k → ea (8 * j + k) = 0) → ∀ p < 6, ∀ h < 4, ∀ u < 64,
      ∏ e ∈ range (lanePlanes p), planeRoot n (fun x => g ^ ea x) z (lanePlane p h e) u ^ 2 ^ e =
        g ^ laRow n ea z p (64 * h + u) ∧
      ((∀ x, ea x < 2 ^ 23) → n ≤ 10 → laRow n ea z p (64 * h + u) < 2 ^ 59)

/-- The link's claim on sides 2 and 3 is link 2's claim on lane 31 of the slots. It holds over any commutative ring, for
any `m`, points `low`, `bit`, `pa`, `u` and table `z`. The left side extends `laneBit z (8 * l + b / 8) (b % 8) x y`
over l < 2^m at `low`, b < 64 at `bit`, x < 512 at `pa` and y < 64 at `u`, so bit k + 8 (j mod 8) of word j div 8
belongs to slot j and index k. The right side extends bit y of word 126,976 + w of slot j over j < 2^(m + 3), w <
4,096 and y < 64. The two sides are equal at the slot point `pl` = bit[3..6] || low, the word point `wd` = pa[0..7] ||
bit[0..3] || pa[7..9] and the bit point `u`. -/
def SidePoint : Prop := ∀ (F : Type) [CommRing F] (m : ℕ) (low bit pa u : ℕ → F) (z : ℕ → ℕ → W),
  let pl := fun i => if i < 3 then bit (3 + i) else low (i - 3)
  let wd := fun i => if i < 7 then pa i else if i < 10 then bit (i - 7) else pa (i - 3)
  Rounds.Circ.Slot.Each.ext m (fun l => Rounds.Circ.Slot.Each.ext 6 (fun b => Rounds.Circ.Slot.Each.ext 9 (fun x => Rounds.Circ.Slot.Each.ext 6 (fun y => el (laneBit z (8 * l + b / 8) (b % 8) x y)) u) pa) bit) low =
    Rounds.Circ.Slot.Each.ext (m + 3) (fun j => Rounds.Circ.Slot.Each.ext 12 (fun w => Rounds.Circ.Slot.Each.ext 6 (fun y => el ((z j (126976 + w)).getLsbD y)) u) wd) pl

/-- Two identities place the plane block, the signature circuit's 1,024 words from 7,168 on, in a slot's words from
114,688 on, as links 0 and 1 need. They hold over any commutative ring, for any function `f` and points `wd` and `pj`.
First, the extension of `f` over the 2^14 words from 114,688 on, at (wd[0..8], 1, 1, 1, 1, wd[8..10]), equals the
extension of `f (sigWord (7168 + w))` over w < 1,024 at `wd`. Second, take `f` as a weight on the first 512 words of
the plane block, and place `f w` at the slot's word `sigWord (7168 + w)` among the 2^13 words from 114,688 on. The
extension of the placed weight at `pj` is pj_8 pj_9 pj_10 pj_11 times the extension of `f` on 9 coordinates at
(pj[0..8], pj_12). -/
def BlockMaps : Prop := ∀ (F : Type) [CommRing F] (f wd pj : ℕ → F),
  Rounds.Circ.Slot.Each.ext 14 (fun w => f (114688 + w)) (fun i => if i < 8 then wd i else if i < 12 then 1 else wd (i - 4)) =
    Rounds.Circ.Slot.Each.ext 10 (fun w => f (sigWord (7168 + w))) wd ∧
  Rounds.Circ.Slot.Each.ext 13 (fun a => ∑ w ∈ range 512, if sigWord (7168 + w) = 114688 + a then f w else 0) pj =
    (∏ i ∈ Ico 8 12, pj i) * Rounds.Circ.Slot.Each.ext 9 f fun i => if i < 8 then pj i else pj (i + 4)

/-- The conjunction of `SideRows`, `SidePoint` and `BlockMaps`. -/
def SideStmt : Prop := SideRows ∧ SidePoint ∧ BlockMaps

end Aggregate.Circuit.Unregistered
