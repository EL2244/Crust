import Aggregate.Inner.Statement.LinkMaps
import Aggregate.Inner.Statement.ProductTrees
/-! # The link of the inner proof

This module defines the link of section 7 of specs/aggregate-inner-proof.md as a protocol of prover messages, draws
and tests. It covers steps 1 to 8: the dense product trees, the Horner fold of step 4, the weight of step 5, the
bottom layer with its reordering of word coordinates, and the final check on the bases. It states that the link keeps
a false value false at any error bound of at least 2^23 / |E|, and a control that true values pass away from the
poles. Both statements assume the sizes that the link reads and a finite field `E` of characteristic 2. A point lists
its lowest coordinate first, and p[i..j] is coordinates i to j - 1. -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.XLink

open Aggregate.Iop.Inner.Trees

variable {E : Type} [Field E] [Fintype E]

/-- The concatenated point a || b, where `a` gives the first `m` coordinates. Coordinate `k` is `a k` for k < m and `b (k
- m)` otherwise. -/
def cat (m : ℕ) (a b : ℕ → E) : ℕ → E := fun k => if k < m then a k else b (k - m)

/-- The point made of the coordinates of `p` from `m` on, so coordinate `k` is `p (m + k)`. -/
def frm (m : ℕ) (p : ℕ → E) : ℕ → E := fun k => p (m + k)

/-- The power x^(|E|/2) of `x`. In a finite field of characteristic 2 it is the square root, so e applications of it
invert e squarings. -/
def sqrt (x : E) : E := x ^ (Fintype.card E / 2)

/-- The claim of step 4 of the link after `k` turns. It starts at `fv 23`, and each turn sets claim = fv_i + g sqrt(claim)
for i = 22 down to 0. -/
def horner (g : E) (fv : ℕ → E) : ℕ → E
  | 0 => fv 23
  | k + 1 => fv (22 - k) + g * sqrt (horner g fv k)

/-- The coefficient cs_o of step 4 of the link. For `o < 24` it is the product of `sqrt^[i] g` over i < o, and otherwise
it is cs_5 times `h`. -/
def cs (g h : E) (o : ℕ) : E :=
  if o < 24 then ∏ i ∈ range o, sqrt^[i] g else (∏ i ∈ range 5, sqrt^[i] g) * h

/-- The weight of step 5 of the link: the sum over o < 25 of eq(o2, o) cs_o eq(sqrt^ex(o)(pr), pt). The last factor runs
over all 13 coordinates of `pr` and `pt`. -/
def wp (g h : E) (pr pt o2 : ℕ → E) : E :=
  ∑ o ∈ range 25, eqv 5 o2 o * cs g h o * ∏ k ∈ range 13, (1 + sqrt^[ex o] (pr k) + pt k)

/-- The order in which step 6 of the link passes word coordinates to `bot`, the round form Bottom. Word coordinate `i` of
`bot` is coordinate `botOrder n i` of (low, seg, side, half), where low has n - 4 coordinates. For n at most 8 the
order is (seg_0, seg_1, low, seg_2, seg_3, side, half), and otherwise the map is the identity. -/
def botOrder (n i : ℕ) : ℕ :=
  if n ≤ 8 then (if i < 2 then n - 4 + i else if i < n - 2 then i - 2 else i) else i

/-- The inverse of `botOrder`. Coordinate `k` of (low, seg, side, half) is word coordinate `botBack n k` of `bot`, so this
map puts the claims of `bot` back in that order. -/
def botBack (n k : ℕ) : ℕ :=
  if n ≤ 8 then (if k < n - 4 then k + 2 else if k < n - 2 then k - (n - 4) else k) else k

/-- What steps 6 to 8 of the link hand on. `link0` is link 0, the claim on the plane block, and `onC2` is the claim on the
oracle O2 in group 1's form. `gPt` and `gkPt` are the points gp and kp for R5, `half` is their half coordinate half'
from step 8, and `gVal` and `gkVal` are the values Gv and Kv. -/
structure Tail (E : Type) where
  link0 : Link E
  onC2 : Claim E
  (gPt gkPt : ℕ → E)
  (half gVal gkVal : E)

/-- Step 8 of the link, on the table claim (`rb`, `tp`, `rt`, `dv`) over the n + 6 coordinates (nib, low, seg, side,
half). It requires the product of dn_k = 1 + tp_k + rt_k to be nonzero, starts from the claim dv / prod dn_k, and runs
`eqRound 4` by rising index over tp'_k = tp_k rt_k / dn_k without seg. After the two tests of step 8 on x_0..x_3 and
on Gv, Kv, it returns the point (nu_0, nu_1) || (nib', low', side', half'), the coordinate half', Gv and Kv. -/
noncomputable def bases (n : ℕ) (rb tp rt : ℕ → E) (dv : E) : Prot ((ℕ → E) × E × E × E) :=
  let dn : ℕ → E := fun k => 1 + tp k + rt k
  let tp' : ℕ → E := fun k => tp k * rt k * (dn k)⁻¹
  check (∏ k ∈ range (n + 6), dn k ≠ 0) <|
  (overCoords (eqRound 4) (List.range (n + 2))
    (dv * (∏ k ∈ range (n + 6), dn k)⁻¹, cat n tp' (frm (n + 4) tp'))).bind fun s =>
  send (Fin 4 → E) fun x => check (∏ b : Fin 4, (1 + rb b * x b) = s.1) <|
  draw (Fin 2 → E) fun ν => send (E × E) fun gk =>
  let low := frm 4 s.2
  let side := s.2 n
  check (∑ b : Fin 4, eqv 2 (point ν) b * x b =
    (1 + side) * gk.1 + side * (1 + low (n - 6)) * (1 + low (n - 5)) * gk.2) <|
  ret (cat 2 (point ν) s.2, s.2 (n + 1), gk.1, gk.2)

/-- Link 0, the claim with value `v` on the plane block. Its slot point is bit[2..6] || low. Its weight on a bit is eq at
the bit point row[6..8] || row[0..4] times eq at the word point row[4..6] || bit[0..2] || row[8..14]. -/
def onBlockL (row bit low : ℕ → E) (v : E) : Link E :=
  ⟨cat 4 (frm 2 bit) low,
    fun b w => eqv 6 (cat 2 (frm 6 row) row) b *
      eqv 10 (cat 2 (frm 4 row) (cat 2 bit (frm 8 row))) w, v⟩

/-- The link's claim on the oracle O2 with value `v`, in group 1's form, where `kp` is `g.logMsg - 1 - n`. The bit weights
are eq at the first 6 coordinates of `bit`, and the row point is the half coordinate `y`, then low[0..n-6], then
`row`. The column weights are eq at row[6 + kp..14], the coordinates of pi above its low `kp`, filled with zeros to
`g.kappa` coordinates. -/
def onC2 (n : ℕ) (g : Group) (row bit low : ℕ → E) (y v : E) : Claim E :=
  let kp := g.logMsg - 1 - n
  ⟨eqv g.kappa (cat (8 - kp) (frm (6 + kp) row) fun _ => 0), eqv 6 bit,
    cat 1 (fun _ => y) (cat (n - 6) low row), v⟩

/-- Steps 6 to 8 of the link, from the claim `P` at the point u[0..6] || pp[0..9] || y, where `y` is the half coordinate.
It runs `dense` of height `n` with the first 10 coordinates as row, then `bot` on n + 2 word coordinates in the order
of `botOrder`, and puts them back by `botBack`, with row* = row' || seg*. It reads VL and VK, makes the test of step
7, runs `bases`, and hands on link 0, the claim on O2 at the bit claim's half coordinate, and the outputs of `bases`,
whose one point serves as both `gPt` and `gkPt`. -/
noncomputable def roots (n : ℕ) (g : Group) (u pp : ℕ → E) (y P : E) : Prot (Tail E) :=
  (dense 10 6 n (P, cat 6 u (cat 9 pp fun _ => y))).bind fun l =>
  (bot 10 (n + 2) (l.1, cat 14 l.2 fun i => l.2 (14 + botOrder n i))).bind fun o =>
  let word : ℕ → E := fun k => o.word (botBack n k)
  let row := cat 10 o.row (frm (n - 4) word)
  let side := word n
  send (E × E) fun v =>
  check (o.value = (1 + side) * v.1 + side * (1 + word (n - 6)) * (1 + word (n - 5)) * v.2) <|
  (bases n o.rb (cat 4 o.tp fun k => o.tp (4 + botBack n k))
    (cat 4 o.rt fun k => o.rt (4 + botBack n k)) o.dv).map fun t =>
  ⟨onBlockL row o.bit word v.1, onC2 n g row o.bit word (word (n + 1)) v.2, t.1, t.1, t.2.1,
    t.2.2.1, t.2.2.2⟩

/-- The link of section 7 of specs/aggregate-inner-proof.md, from xi'[0..11], the half coordinate `xi 11`, LL0 = `ll` and
NL0 = `nl`, with `g` as group 1. It runs steps 1 to 5 by `dense` of height 5, `horner` and 27 rounds of `plainRounds`,
and it requires claim = Wp Av (P0 + 1), with Wp given by `wp`. It then runs `roots` on P0 and returns link 0, the
claim on O2, the claim with value Av on the table omega at row point o2 || pt[6..12] and column point pp, and the
outputs for R5. -/
noncomputable def xlink (n : ℕ) (g : Group) (xi : ℕ → E) (ll nl : E) : Prot (LinkOut E) :=
  draw E fun w =>
  (dense 6 7 5 (ll + w * (ll + nl), cat 10 xi (cat 1 (fun _ => w) (frm 10 xi)))).bind fun l =>
  let o1 := frm 6 l.2
  let pr := cat 6 l.2 (frm 11 l.2)
  send (Fin 25 → E) fun f => check (l.1 + 1 = ∑ o : Fin 25, eqv 5 o1 o * f o) <|
  draw (E × E) fun gh =>
  let fv := Function.update (point f) 5 (f 5 + gh.2 ^ 32 * f 24)
  (plainRounds 27 (horner gh.1 fv 23)).bind fun s =>
  let d := s.2
  let pt : ℕ → E := fun k => if k < 6 then d (5 - k) else d k
  let o2 : ℕ → E := fun k => d (17 - k)
  let pp : ℕ → E := fun k => if k < 4 then d (21 - k) else d (18 + k)
  send (E × E) fun pa => check (s.1 = wp gh.1 gh.2 pr pt o2 * pa.2 * (pa.1 + 1)) <|
  (roots n g pt pp (pt 12) pa.1).map fun t =>
  ⟨t.link0, t.onC2, ⟨4, cat 5 o2 (frm 6 pt), pp, pa.2⟩, t.gPt, t.gkPt, t.half, t.gVal, t.gkVal⟩

/-- The bounds on the sizes that the link reads. `n` is at least 6, and `logMsg` of group 1 of the opening lies from n + 1
to n + 5. The column bits `kappa` of group 1, less one, are at least 4 + (n + 5 - `logMsg`), so the planes of O2 fit
in the low bits of a row. -/
def Sizes (n : ℕ) (g : Group) : Prop :=
  6 ≤ n ∧ n + 1 ≤ g.logMsg ∧ g.logMsg ≤ n + 5 ∧ 4 + (n + 5 - g.logMsg) ≤ g.kappa - 1

/-- The statement that the link is sound. Take fields `K` and `E`, with `E` finite of characteristic 2, parts `P` whose
sizes meet `Sizes`, and an error `κ` of at least 2^23 / |E|. Then `xlink` keeps a false claim false, except with
chance at most `κ` in each round. The bound covers the twist by g and h, of degree 2^23, and every other round of the
link has degree at most 4. -/
def XLinkStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] (P : Parts K E)
    (κ : ℚ), Sizes P.n P.g₁ → 2 ^ 23 / (Fintype.card E : ℚ) ≤ κ → P.XLinkOk κ (xlink P.n P.g₁)

/-- The statement that the link is complete. Take fields `K` and `E`, with `E` finite of characteristic 2, parts `P` whose
sizes meet `Sizes`, and `δ` with 0 <= `δ` < 1 - 1 / |E|. Then `P.XLinkLive δ` holds for `xlink`: true values pass, and
only the poles, such as a zero `dn_k` in step 8, can stop them. -/
def XLinkLiveStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] (P : Parts K E)
    (δ : ℚ), Sizes P.n P.g₁ → 0 ≤ δ → δ < 1 - 1 / (Fintype.card E : ℚ) →
    P.XLinkLive δ (xlink P.n P.g₁)

end Aggregate.Iop.Inner.XLink
