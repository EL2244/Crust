import Aggregate.Circuit.Statement.Slot
/-! # Good tables of the inner proof: definitions

This module defines the integers that the planes of a slot's plane block encode, and the conditions under which a
table of slots is good for an inner proof's statement. A polynomial is the function that gives its integer
coefficients, and a congruence of polynomials holds at each coefficient. Good means three things: each signer's slot
meets the slot circuit and its ring rows modulo q, the 27 rows of the digest hold modulo the prime of each half, and
the spare slots show the digest words. The planes, digits and ring rows follow sections 2 and 5 of specs/aggregate-inner-proof.md. The digest is the ring digest
of section 1 of specs/two-layer-variants.md, with 16 spare slots, key
rows 37 to 68, and digest words in blocks 7 to 14 and 20 to 24. -/

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot

namespace Aggregate.Iop.Decode

/-- The prime of half `π`. It is q for half 0 and q' = 8,257,537 for any other half. -/
def qHalf (π : ℕ) : ℤ := if π = 0 then q else 8257537
/-- The constant 67,083,712. It weighs Z(2) and Z(4) in the values that a spare slot holds. -/
def RX : ℤ := 67083712

/-- Coefficient `c` of the product of `f` and `g` in Z[X]/(X^n + 1), for `c` < `n`. Only the coefficients of `f` and `g`
below `n` count, and a term that wraps past X^n changes sign. -/
def mulX (n : ℕ) (f g : ℕ → ℤ) (c : ℕ) : ℤ :=
  ∑ x ∈ range n, f x * if x ≤ c then g (c - x) else -g (c + n - x)

/-- The plane block of a slot with words `z`. Its word `x` is word 7,168 + `x` of the slot. -/
def blk (z : ℕ → W) : ℕ → W := fun x => z (7168 + x)

/-- Plane `π` of coefficient `u` of the plane block `L`, as the integer 0 or 1. It is bit 4 (`u` mod 16) + (`π` mod 4) of
word 16 (`π` div 4) + `u` div 16. -/
def plane (L : ℕ → W) (π u : ℕ) : ℤ :=
  bit ((L (16 * (π / 4) + u / 16)).getLsbD (4 * (u % 16) + π % 4))

/-- The `n` planes from plane `π` on, at coefficient `u`, read as a binary number. Plane `π` + e has weight 2^e. -/
def bits (L : ℕ → W) (π n u : ℕ) : ℤ := ∑ e ∈ range n, 2 ^ e * plane L (π + e) u

/-- The value Z(m) = z_m + 524,091 at coefficient `u` of polynomial `m` of the response. It is the sum of 2^e times plane
20 m + e for e < 19, plus 523,895 times plane 20 m + 19. -/
def Z (L : ℕ → W) (m u : ℕ) : ℤ := bits L (20 * m) 19 u + 523895 * plane L (20 * m + 19) u

/-- The low digit lo_m of coefficient `u`. It is the sum of 2^e times plane 20 m + e for e < 10, plus 631 times plane 20 m
+ 19. -/
def loD (L : ℕ → W) (m u : ℕ) : ℤ := bits L (20 * m) 10 u + 631 * plane L (20 * m + 19) u
/-- The high digit hi_m of coefficient `u`. It is the sum of 2^e times plane 20 m + 10 + e for e < 9, plus 511 times plane
20 m + 19, so Z(m) = lo_m + 1,024 hi_m. -/
def hiD (L : ℕ → W) (m u : ℕ) : ℤ := bits L (20 * m + 10) 9 u + 511 * plane L (20 * m + 19) u
/-- Digit 10 of coefficient `u`: the sum of 2^k h_k for k < 6, plus 64 pos and 128 neg. Bit h_k is plane 122 + 24 k, pos
is plane 250 and neg is plane 251. -/
def hc (L : ℕ → W) (u : ℕ) : ℤ :=
  ∑ k ∈ range 6, 2 ^ k * plane L (122 + 24 * k) u + 64 * plane L 250 u + 128 * plane L 251 u

/-- Digit `i` of coefficient `u` of a slot. Digits 0 to 4 are `loD`, digits 5 to 9 are `hiD` of polynomials 0 to 4, digit
10 is `hc`, and any higher digit is zero. -/
def digit (L : ℕ → W) (i u : ℕ) : ℤ :=
  if i < 5 then loD L i u else if i < 10 then hiD L (i - 5) u else if i = 10 then hc L u else 0

/-- The first value that a spare slot holds at coefficient `u`. It is lo_0 + 64 Z(1) + `RX` Z(2). -/
def c1 (L : ℕ → W) (u : ℕ) : ℤ := loD L 0 u + 64 * Z L 1 u + RX * Z L 2 u
/-- The second value that a spare slot holds at coefficient `u`. It is hi_0 + 64 Z(3) + `RX` Z(4). -/
def c2 (L : ℕ → W) (u : ℕ) : ℤ := hiD L 0 u + 64 * Z L 3 u + RX * Z L 4 u

/-- The plane block `L` shows the digest words `clear`. They agree at each word `x` with `x` div 16 from 7 to 14 or from
20 to 24. -/
def Shows (L clear : ℕ → W) : Prop := ∀ x, x / 16 ∈ Icc 7 14 ∪ Icc 20 24 → L x = clear x

/-- The value k' + 32 (v' + x) at coefficient `u` of polynomial `k` of w, where x is plane 121 + 24 k. Bit 0 of k' is
plane 120 + 24 k, and bits 1 to 4 are the four planes from 116 + 24 k on. The term v' takes bits 0 to 15 from plane
100 + 24 k on, bit 16 from plane 123 + 24 k, and 130,816 times plane 244 + k. -/
def yv (L : ℕ → W) (k u : ℕ) : ℤ :=
  plane L (120 + 24 * k) u + 2 * bits L (116 + 24 * k) 4 u +
    32 * (bits L (100 + 24 * k) 16 u + 2 ^ 16 * plane L (123 + 24 * k) u +
      130816 * plane L (244 + k) u + plane L (121 + 24 * k) u)

/-- The data of an inner proof's statement that a good table refers to. `R` π i c gives the coefficients of key row c at
offset i in half π, `bm` is the set of set offsets, and `M` i is the message of offset i. `clear` k gives the digest
words that spare slot k must show. -/
structure InnerStmt where
  R : ℕ → ℕ → ℕ → ℕ → ℤ
  bm : Finset ℕ
  M : ℕ → List Octet
  clear : ℕ → ℕ → W

/-- The slot that holds the set offset `i`. It is 16 plus the number of set offsets below `i`. -/
def InnerStmt.slot (l : InnerStmt) (i : ℕ) : ℕ := 16 + #{j ∈ l.bm | j < i}

/-- The seven ring rows modulo q of a slot with plane block `L`, on the key rows `R`. Some w must satisfy, for each k < 6
and coefficient, `yv` = 32 w_k - 1 mod q and sum over m < 5 of R[5 k + m] (Z(m) - 524,091) + R[30 + k] (pos + (q - 1)
neg) - w_k = 0 mod q in Z[X]/(X^256 + 1). Also R[36] must equal, coefficient by coefficient modulo q, the nibble of tr
in planes 252 to 255. -/
def RingRows (R : ℕ → ℕ → ℤ) (L : ℕ → W) : Prop :=
  (∃ w : ℕ → ℕ → ℤ, ∀ k < 6, ∀ u < 256, yv L k u ≡ 32 * w k u - 1 [ZMOD q] ∧
    ∑ m ∈ range 5, mulX 256 (R (5 * k + m)) (fun n => Z L m n - 524091) u +
      mulX 256 (R (30 + k)) (fun n => plane L 250 n + (q - 1) * plane L 251 n) u - w k u
      ≡ 0 [ZMOD q]) ∧
  ∀ u < 256, R 36 u - bits L 252 4 u ≡ 0 [ZMOD q]

/-- The polynomial a<k - i> of the ring digest's ring check at `o` = 37, and b<k - i> at `o` = 53. For `i` at most `k` it
is row `o` + `k` - `i` of `R`. Otherwise it is Y times row `o` + 16 + `k` - `i` in Z[Y]/(Y^256 + 1): each coefficient
moves up one place, and coefficient 255 returns to place 0 with its sign changed. -/
def turn (R : ℕ → ℕ → ℤ) (o k i : ℕ) : ℕ → ℤ := fun u =>
  if i ≤ k then R (o + k - i) u
  else if u = 0 then -R (o + 16 + k - i) 255 else R (o + 16 + k - i) (u - 1)

/-- The slot of each set offset meets the slot circuit for that offset's message. The table `T` gives each slot its words. -/
def InnerStmt.Circuit (l : InnerStmt) (T : ℕ → ℕ → W) : Prop :=
  ∀ i ∈ l.bm, (slotCirc (l.M i)).check (T (l.slot i))

/-- The slot of each set offset meets its ring rows modulo q (`RingRows`). The rows are those of that offset's key in half
0. -/
def InnerStmt.Ring (l : InnerStmt) (T : ℕ → ℕ → W) : Prop :=
  ∀ i ∈ l.bm, RingRows (l.R 0 i) (blk (T (l.slot i)))

/-- In each half π < 2, the 27 rows of the digest hold modulo `qHalf` π at each coefficient below 256. The rows use the
key rows of half π and take products modulo Y^256 + 1. For k < 16, the sum over set offsets j and digits i < 11 of
`turn` of j's rows at 37, k, i times digit i of j's slot is congruent to `c1` of spare slot k. For k < 11, the same
sum with `turn` at 53 is congruent to `c2` of spare slot k. -/
def InnerStmt.DigestRows (l : InnerStmt) (T : ℕ → ℕ → W) : Prop :=
  ∀ π < 2, ∀ u < 256,
    (∀ k < 16, ∑ j ∈ l.bm, ∑ i ∈ range 11, mulX 256 (turn (l.R π j) 37 k i)
      (digit (blk (T (l.slot j))) i) u ≡ c1 (blk (T k)) u [ZMOD qHalf π]) ∧
    ∀ k < 11, ∑ j ∈ l.bm, ∑ i ∈ range 11, mulX 256 (turn (l.R π j) 53 k i)
      (digit (blk (T (l.slot j))) i) u ≡ c2 (blk (T k)) u [ZMOD qHalf π]

/-- Each spare slot k < 16 shows its digest words. Its plane block agrees with `clear` k in the sense of `Shows`. -/
def InnerStmt.Clear (l : InnerStmt) (T : ℕ → ℕ → W) : Prop := ∀ k < 16, Shows (blk (T k)) (l.clear k)

/-- A table `T` of slots is good for the statement `l` if three conditions hold. The slots of the set offsets meet the
slot circuit and their ring rows, the digest's rows hold in both halves, and the spare slots show the digest words. -/
def InnerStmt.Good (l : InnerStmt) (T : ℕ → ℕ → W) : Prop :=
  (l.Circuit T ∧ l.Ring T) ∧ l.DigestRows T ∧ l.Clear T

end Aggregate.Iop.Decode
