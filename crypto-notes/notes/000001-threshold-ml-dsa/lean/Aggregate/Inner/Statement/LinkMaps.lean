import Aggregate.Inner.Statement.Basics
/-! # The link of the inner proof: plane roots, link rows and the link's obligations

This module covers the link of section 7 of specs/aggregate-inner-proof.md, which runs after R1 of section 6 and
before R2. It defines the bits of the plane block and of `O2`, the plane roots over the bases, the two lists of each
link row, and the multilinear extension of a table in two halves. It then states what the link must deliver: a
soundness bound when the values read in R1 are false, and a control that true values pass. -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner

/-- The claims that the link hands on. `link0` is the claim on the plane block, `onC2` the claim on `O2`, and `omega` the
claim on the table `omega`. `gPt` (n + 2 coordinates) and `gkPt` (n coordinates) are the points `gp` and `kp` for R5,
`half` is their shared half coordinate, and `gVal` and `gkVal` are the values `Gv` and `Kv` claimed there. -/
structure LinkOut (E : Type) where
  link0 : Link E
  onC2 : Claim E
  omega : Leaving E
  (gPt gkPt : ℕ → E)
  (half gVal gkVal : E)

section
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- Bit of plane `pl` of coefficient `u` of slot `j` in the table `a`. It is bit 4 (u mod 16) + (pl mod 4) of word 7168 +
16 (pl div 4) + u div 16 of the slot, so plane 4 b + d of coefficient 16 y + i is bit 4 i + d of word 16 b + y of the
plane block. -/
def planeBit (n lr0 : ℕ) (a : Tab K) (j pl u : ℕ) : Prop :=
  (wordNat β (slot n lr0 a j (7168 + 16 * (pl / 4) + u / 16))).testBit (4 * (u % 16) + pl % 4)

/-- The bit of `O2` at key `key`, position `l` and plane `pl`, in half `π`, read from the table `b`. With w = ((pl mod 16)
64 + l) 2^n / 64 + key div 64, it is bit key mod 64 of row 2 (w mod 2^m1) + π of column (pl div 16) 2^(n + 4 - m1) + w
div 2^m1. This follows the cut of long columns into columns of 2^m1 words and the interleaving of the two halves by
rows. -/
def c2Bit (n m1 : ℕ) (b : Tab K) (π : Fin 2) (key l pl : ℕ) : Prop :=
  let w := (pl % 16 * 64 + l) * (2 ^ n / 64) + key / 64
  (wordNat β (b (pl / 16 * 2 ^ (n + 4 - m1) + w / 2 ^ m1) (2 * (w % 2 ^ m1) + π))).testBit (key % 64)

variable {E : Type} [Field E]

/-- The plane root of half `π` at column x = pl + 256 side and position `u`, over the bases `G` and `Gk`. For x < 256 it
is the product of `G π (4 j + h)` over slots j and h < 4 where plane x of coefficient 64 h + u of slot j is set.
Otherwise it is the product of `Gk π key` over the keys whose bit of `O2` at (key, u, x - 256) is set. -/
noncomputable def planeRoot (n lr0 m1 : ℕ) (G Gk : Fin 2 → ℕ → E) (a b : Tab K) (π : Fin 2)
    (x u : ℕ) : E :=
  if x < 256 then
    ∏ j ∈ range (2 ^ n), ∏ h ∈ range 4,
      if planeBit β n lr0 a j x (64 * h + u) then G π (4 * j + h) else 1
  else ∏ key ∈ range (2 ^ n), if c2Bit β n m1 b π key u (x - 256) then Gk π key else 1

/-- The Frobenius exponent of position `o` in a list: `ex o` is o, except that position 24 gets 5. -/
def ex (o : ℕ) : ℕ := if o = 24 then 5 else o

/-- The product of list `k0` of link row `row` = l + 64 m in half `π`, with the table `om` as `omega`. It multiplies over
positions o < 32 the values D^(2^(ex o)) + 1, where D sums `om` at (o + 32 cs, x) times (`root π x l` + 1) over
columns x < 512, and cs = (m mod 16) + 16 k0 + 32 (m div 16). A zero row of `om` gives the factor 1, and in
characteristic 2 a row with a single 1 gives a Frobenius power of that column's plane root. -/
noncomputable def listProd (om : ℕ → ℕ → E) (root : Fin 2 → ℕ → ℕ → E) (k0 : ℕ) (π : Fin 2)
    (row : ℕ) : E :=
  ∏ o ∈ range 32, ((∑ x ∈ range 512,
    om (o + 32 * (row / 64 % 16 + 16 * k0 + 32 * (row / 64 / 16))) x * (root π x (row % 64) + 1)) ^
      2 ^ ex o + 1)

/-- The multilinear extension of a table `T` with two halves, at the point `p` of `m` coordinates and the half coordinate
`y`. It is the sum over x < 2^m of eq(p, x) ((1 + y) T 0 x + y T 1 x). -/
def extHalves (m : ℕ) (p : ℕ → E) (y : E) (T : Fin 2 → ℕ → E) : E :=
  ∑ x ∈ range (2 ^ m), eqv m p x * ((1 + y) * T 0 x + y * T 1 x)

end

namespace Parts
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] (P : Parts K E)

/-- The values `ll` and `nl` that R1 reads for the link are true over the bases `G` and `Gk`. Each equals the extension in
two halves, at the first 11 coordinates of `xi` with coordinate 11 as the half, of the lists of the link rows: list 0
(L) for `ll` and list 1 (N) for `nl`, with the plane roots taken from `a` and `b` and `omega` from the fixed tables. -/
def LinkInTrue (G Gk : Fin 2 → ℕ → E) (a b : Tab K) (xi : ℕ → E) (ll nl : E) : Prop :=
  let root := planeRoot P.β P.n P.lr0 (P.g₁.logMsg - 1) G Gk a b
  ll = extHalves 11 xi (xi 11) (listProd (P.data.tab 4) root 0) ∧
    nl = extHalves 11 xi (xi 11) (listProd (P.data.tab 4) root 1)

/-- All claims in the link's output `o` are true. The claim on the plane block holds on `a`, the claim on `O2` holds on
`b`, and the claim on `omega` holds on the fixed tables. The values `gVal` and `gkVal` equal the extensions of `G` and
`Gk` at `gPt` and `gkPt` under the shared half coordinate. -/
def LinkOutTrue (G Gk : Fin 2 → ℕ → E) (a b : Tab K) (o : LinkOut E) : Prop :=
  o.link0.Holds P.β P.n P.lr0 10 a ∧ o.onC2.Holds P.β P.g₁ b ∧ o.omega.Holds P.data ∧
    extHalves (P.n + 2) o.gPt o.half G = o.gVal ∧ extHalves P.n o.gkPt o.half Gk = o.gkVal

/-- The soundness obligation of a link verifier `xlink`, for any bases `G` and `Gk`. It assumes that `omega` has 11 row
bits and 9 column bits, and that positions 25 to 31 of each of its 64 classes are zero. It ranges over every `a`,
every point `xi`, and every `b` that satisfies `On` for group 1 and the columns of `O2` and `O3`. If the values `ll`
and `nl` read in R1 fail `LinkInTrue`, then `xlink xi ll nl` is `Doomed` for the goal `LinkOutTrue` at the
round-by-round error `κ`. -/
def XLinkOk (κ : ℚ) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) : Prop :=
  P.data.rb 4 = 11 → P.data.cb 4 = 9 →
  (∀ c < 64, ∀ o < 32, 25 ≤ o → ∀ x < 512, P.data.tab 4 (o + 32 * c) x = 0) →
  ∀ G Gk a b xi ll nl, On P.g₁ (P.ids₂ ∪ P.ids₃) b → ¬ P.LinkInTrue G Gk a b xi ll nl →
    Doomed (ENNReal.ofReal κ) (P.LinkOutTrue G Gk a b) (xlink xi ll nl)

/-- The control of the link: true values are not doomed. It makes the same assumptions on `omega` and on `b` as `XLinkOk`.
If the values `ll` and `nl` read in R1 satisfy `LinkInTrue`, then `xlink xi ll nl` is not `Doomed` for the goal
`LinkOutTrue` at the round-by-round error `δ`. -/
def XLinkLive (δ : ℚ) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) : Prop :=
  P.data.rb 4 = 11 → P.data.cb 4 = 9 →
  (∀ c < 64, ∀ o < 32, 25 ≤ o → ∀ x < 512, P.data.tab 4 (o + 32 * c) x = 0) →
  ∀ G Gk a b xi ll nl, On P.g₁ (P.ids₂ ∪ P.ids₃) b → P.LinkInTrue G Gk a b xi ll nl →
    ¬ Doomed (ENNReal.ofReal δ) (P.LinkOutTrue G Gk a b) (xlink xi ll nl)

end Parts

end Aggregate.Iop.Inner
