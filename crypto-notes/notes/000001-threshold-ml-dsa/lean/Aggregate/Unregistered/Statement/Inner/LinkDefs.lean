import Aggregate.Inner.Statement.LinkMaps
import Aggregate.Unregistered.Statement.Inner.Defs
import Aggregate.Unregistered.Statement.Key.WideDefs
/-! # The link of the inner proof for unregistered keys: statements

This module states what the link of the inner verifier takes in and hands on, in the form for unregistered keys. It
follows section 7 of specs/aggregate-inner-proof.md, as changed by the paragraph on the link in section 5 of specs/unregistered-keys.md. It defines the bits of
the plane block, of O2 and of lane 31, the plane roots of
the four sides, and the products of the link rows. It then states the soundness of the link and its control. -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered (sigWord wordAt lane31)
open scoped Classical

namespace Aggregate.Iop.Inner.Any

/-- The output of the link: `link0` and `link2` are the claims on O1 for the plane block and for lane 31, `onC2` is the
claim on O2, and `omega` is the claim on the table omega. The points `gPt`, `gkPt`, `gaPt` with the values `gVal`,
`gkVal`, `gaVal` are the claims (gp, Gv), (kp, Kv), (ap, Ua) on the bases Gb, Kb, Ab. The field `half` is the half
coordinate that the first two of these share. -/
structure LinkOut (E : Type) where
  (link0 link2 : Link E)
  onC2 : Claim E
  omega : Leaving E
  (gPt gkPt gaPt : ℕ → E)
  (half gVal gkVal gaVal : E)

section
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- Plane `pl` of coefficient `u` is set in the plane block of slot `j` of the table `a`. This is bit 4 (u mod 16) + (pl
mod 4) of word 7168 + 16 (pl div 4) + u div 16 of the signature circuit. The map `sigWord` gives the place of that
word in the slot. -/
def planeBit (n lr0 : ℕ) (a : Tab K) (j pl u : ℕ) : Prop :=
  (wordNat β (slot n lr0 a j (sigWord (7168 + 16 * (pl / 4) + u / 16)))).testBit (4 * (u % 16) + pl % 4)

/-- The bit of O2 at (`key`, `l`, `pl`) in half `π` is set in the table `b`. With nc = 2^(m1 - n), it is bit key mod 64 of
word w = ((pl mod nc) 64 + l) (2^n div 64) + key div 64 of column pl div nc, which stands at row 2 w + `π`. Here `n`
is nu and `m1` is hc. -/
def c2Bit (n m1 : ℕ) (b : Tab K) (π : Fin 2) (key l pl : ℕ) : Prop :=
  let nc := 2 ^ (m1 - n)
  (wordNat β (b (pl / nc) (2 * ((pl % nc * 64 + l) * (2 ^ n / 64) + key / 64) + π))).testBit (key % 64)

/-- Bit `u` is set in the word of slot `j` at lane 31, block k + 8 y, step t. The plane `pa` gives y = pa div 128 and t =
pa mod 128. -/
def laneBit (n lr0 : ℕ) (a : Tab K) (j k pa u : ℕ) : Prop :=
  (wordNat β (slot n lr0 a j (wordAt (lane31 k (pa / 128) (pa % 128))))).testBit u

variable {E : Type} [Field E]

/-- The plane root PL in half `π` at column `x` = pi + 256 side of omega and position `u`. For x < 256 it multiplies `G π
(4 * j + h)` over the set bits of plane x at coefficient 64 h + u of slot j, and for 256 <= x < 512 it multiplies `Gk
π key` over the set bits of O2 at (key, u, x - 256). For x >= 512 it multiplies `Ga (8 * j + k)` over the set bits of
lane 31 at plane x - 512 in half 0, and it is 1 in half 1. -/
noncomputable def planeRoot (n lr0 m1 : ℕ) (G Gk : Fin 2 → ℕ → E) (Ga : ℕ → E) (a b : Tab K) (π : Fin 2)
    (x u : ℕ) : E :=
  if x < 256 then
    ∏ j ∈ range (2 ^ n), ∏ h ∈ range 4, if planeBit β n lr0 a j x (64 * h + u) then G π (4 * j + h) else 1
  else if x < 512 then ∏ key ∈ range (2 ^ n), if c2Bit β n m1 b π key u (x - 256) then Gk π key else 1
  else if π = 0 then
    ∏ j ∈ range (2 ^ n), ∏ k ∈ range 8, if laneBit β n lr0 a j k (x - 512) u then Ga (8 * j + k) else 1
  else 1

/-- The product of list `k0` (0 for L, 1 for N) of link row `row` = l + 64 m in half `π`, whose class is cs = (m mod 16) +
16 k0 + 32 (m div 16). Position o < 32 gives the factor s^(2^(ex o)) + 1, where s sums `om` at (o + 32 cs, x) times
(the root at (x, l), plus 1) over the 1024 columns x. In characteristic 2 the factor is that root to the power 2^(ex
o) if the row of `om` holds a single 1, at column x, and zeros elsewhere, and it is 1 if the row is zero. -/
noncomputable def listProd (om : ℕ → ℕ → E) (root : Fin 2 → ℕ → ℕ → E) (k0 : ℕ) (π : Fin 2)
    (row : ℕ) : E :=
  ∏ o ∈ range 32, ((∑ x ∈ range 1024,
    om (o + 32 * (row / 64 % 16 + 16 * k0 + 32 * (row / 64 / 16))) x * (root π x (row % 64) + 1)) ^
      2 ^ ex o + 1)

end

namespace Parts
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] (P : Parts K E)

/-- The values LL0 and NL0 that step R1 reads, here `ll` and `nl`, are true for the bases `G`, `Gk`, `Ga` and the tables
`a`, `b`. They are the extensions of the L and N products of the 2^12 link rows, at coordinates 0 to 11 of `xi` for
the row and coordinate 12 for the half. The products use `P.data.tab 4` as omega. -/
def LinkInTrue (G Gk : Fin 2 → ℕ → E) (Ga : ℕ → E) (a b : Tab K) (xi : ℕ → E) (ll nl : E) : Prop :=
  let root := planeRoot P.β P.n P.lr0 (P.g₁.logMsg - 1) G Gk Ga a b
  ll = extHalves 12 xi (xi 12) (listProd (P.data.tab 4) root 0) ∧
    nl = extHalves 12 xi (xi 12) (listProd (P.data.tab 4) root 1)

/-- All seven claims of the output `o` are true. Links 0 and 2 hold on `a`, the claim on O2 holds on `b`, and the claim on
omega holds on the fixed data. The extensions of `G` (n + 2 coordinates and the half), `Gk` (n coordinates and the
half) and `Ga` (n + 3 coordinates) take the stated values at their points. -/
def LinkOutTrue (G Gk : Fin 2 → ℕ → E) (Ga : ℕ → E) (a b : Tab K) (o : LinkOut E) : Prop :=
  LinkAt P.β P.n P.lr0 0 o.link0 a ∧ LinkAt P.β P.n P.lr0 2 o.link2 a ∧ o.onC2.Holds P.β P.g₁ b ∧
    o.omega.Holds P.data ∧ extHalves (P.n + 2) o.gPt o.half G = o.gVal ∧
    extHalves P.n o.gkPt o.half Gk = o.gkVal ∧
    ∑ x ∈ range (2 ^ (P.n + 3)), eqv (P.n + 3) o.gaPt x * Ga x = o.gaVal

/-- The table omega has 12 row bits and 10 column bits. It is zero at row o + 32 c for each class c < 128, each position o
from 25 to 31 and each column below 1024. -/
def OmegaShape : Prop :=
  P.data.rb 4 = 12 ∧ P.data.cb 4 = 10 ∧ ∀ c < 128, ∀ o < 32, 25 ≤ o → ∀ x < 1024, P.data.tab 4 (o + 32 * c) x = 0

/-- Soundness of the link `xlink`, for any bases, tables and inputs. Assume that omega has its shape, that `b` is a table
of group 1 on the columns of O2 and O3, and that `ll` and `nl` are not both true at `xi`. Then the run `xlink xi ll
nl` is `Doomed` at error `κ` for the goal that all its output claims are true. -/
def XLinkOk (κ : ℚ) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) : Prop :=
  P.OmegaShape → ∀ G Gk Ga a b xi ll nl, On P.g₁ (P.ids₂ ∪ P.ids₃) b → ¬ P.LinkInTrue G Gk Ga a b xi ll nl →
    Doomed (ENNReal.ofReal κ) (P.LinkOutTrue G Gk Ga a b) (xlink xi ll nl)

/-- The control of the link `xlink`, for any bases, tables and inputs. Assume that omega has its shape, that `b` is a
table of group 1 on the columns of O2 and O3, and that `ll` and `nl` are both true at `xi`. Then the run `xlink xi ll
nl` is not `Doomed` at error `δ` for the goal that all its output claims are true. -/
def XLinkLive (δ : ℚ) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) : Prop :=
  P.OmegaShape → ∀ G Gk Ga a b xi ll nl, On P.g₁ (P.ids₂ ∪ P.ids₃) b → P.LinkInTrue G Gk Ga a b xi ll nl →
    ¬ Doomed (ENNReal.ofReal δ) (P.LinkOutTrue G Gk Ga a b) (xlink xi ll nl)

end Parts

end Aggregate.Iop.Inner.Any
