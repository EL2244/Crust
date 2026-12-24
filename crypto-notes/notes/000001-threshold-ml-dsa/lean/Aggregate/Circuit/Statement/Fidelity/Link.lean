import Aggregate.Circuit.Statement.Fidelity.InnerVerifier
import Aggregate.Circuit.Statement.Fidelity.Trees
/-! # The link and link 1 inside the outer circuit

This module records the rows by which the outer circuit runs the link of section 7 of specs/aggregate-inner-proof.md.
The link ties the link rows of the arithmetic table to the bits of the slots and of the oracle O2. The module also
records link 1, which ties the digest words to the oracle O1, and the weights of links 0 and 1 at a point. Link 1 has
the form of the ring digest (section 1 of specs/two-layer-variants.md), with 2,928 digest words and a slot point of
four coordinates. The rows have coefficients in a type `R` with operations `O`, and they come in a fixed order. -/
open Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Tree

namespace Aggregate.Iop.Fidelity.Link

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Tree

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- Returns the list of `n` entries `x`, sqrt(x), sqrt(sqrt(x)), and so on. Each square root is a hint that a row fixes. -/
def ladder : Nat → Lc R → M R (List (Lc R))
  | 0, _ => pure []
  | 1, x => pure [x]
  | n + 2, x => do
    let s ← sqrtHint O x
    let l ← ladder (n + 1) s
    pure (x :: l)

/-- Reads the 25 elements fv_0 to fv_24 of step 3 of the link in seven reads, six of four elements and one of a single
element. It returns them in order. -/
def readSlots : T R (List (Lc R)) := do
  let w ← eachT O (List.range 7) fun i => readEs O (min 4 (25 - i * 4))
  pure w.flatten

/-- Pads `v` with zeros to 32 entries and evaluates its multilinear extension at the point `p`, which is the sum over `o`
of eq(p, o) v_o. -/
def slots (v p : List (Lc R)) : M R (Lc R) :=
  foldList O (v ++ List.replicate (32 - v.length) []) p

/-- Adds the row that requires `want` = (1 + `side`) `v0` + `side` (1 + `x`)(1 + `y`) `v1`. This is the test of step 7 of
the link and the last test of step 8. -/
def sides (side v0 x y v1 want : Lc R) : M R Unit := do
  let b ← prod O [compl O x, compl O y, v1]
  assertMul side (add O v0 b) (add O want v0)

/-- Computes the claim of step 4 of the link from the values `y`. It adds h^32 y_24 to y_5, starts from y_23, and for i
from 22 down to 0 sets the claim to y_i + `g` times the square root of the claim. Each square root is a hint that a
row fixes. -/
def horner (g h : Lc R) (y : List (Lc R)) : M R (Lc R) := do
  let hh ← turns (fun a _ => sq O a) (List.range 5) h
  let t ← mul O hh (y.getD 24 [])
  let z := Tree.put (ofList y) 5 (add O (y.getD 5 []) t)
  eachFold O (List.range 23) (z 23) fun claim i => do
    let s ← sqrtHint O claim
    mulAdd O g s (z (22 - i))

/-- Returns the running products `w`, `w` l_0, `w` l_0 l_1, and so on, one more entry than `l` has. -/
def running : List (Lc R) → Lc R → M R (List (Lc R))
  | [], w => pure [w]
  | x :: l, w => do
    let t ← mul O w x
    let r ← running l t
    pure (w :: r)

/-- Computes one turn of the loop that builds the weights of step 5 of the link, with one entry for each position o < 24.
For `none` it returns cs_o, the product of the iterated square roots of `g` below o. For `some k` it multiplies entry
e of `w` by eq(sqrt^e(r_k), pt_k), using the square roots of 1 + r_k. -/
def rung (g : Lc R) (r pt : Pt R) (w : List (Lc R)) : Option Nat → M R (List (Lc R))
  | none => do
    let l ← ladder O 24 g
    let w0 ← mul O (one O) (one O)
    running O (l.take 23) w0
  | some k => do
    let l ← ladder O 24 (compl O (r k))
    seq (fun e => mul O (w.getD e []) (add O (l.getD e []) (pt k))) (List.range 24)

/-- Builds the weights cs_o eq(sqrt^ex(o)(pr), pt) over the coordinates in the order 5 down to 0, then 6 to 12, and uses h
times entry 5 for position 24. It requires that `value` + 1 equals the extension of `y0` at `fs`, which is step 3 of
the link. It then requires that `claim` equals `av` (`pv` + 1) times the extension of the weights at `sp`, which is
step 5. -/
def twist (g h : Lc R) (y0 : List (Lc R)) (fs r pt sp : Pt R) (value claim pv av : Lc R) : M R Unit := do
  let w ← eachFold O (none :: [5, 4, 3, 2, 1, 0, 6, 7, 8, 9, 10, 11, 12].map some) [] (rung O g r pt)
  let t ← mul O h (w.getD 5 [])
  let two ← each O [(y0, fs), (w ++ [t], sp)] fun x => slots O x.1 (toList 5 x.2)
  assertEq O (two.getD 0 []) (compl O value)
  let u ← mul O (two.getD 1 []) av
  assertMul u (compl O pv) claim

/-- Maps index `i` of a word coordinate of the bottom step to its position in the order (low, seg, side, half) of the
dense step. For `n` at most 8 the bottom order is (seg_0, seg_1, low, seg_2, seg_3, side, half). For larger `n` the
map is the identity. -/
def botOrder (n i : Nat) : Nat :=
  if n ≤ 8 then (if i < 2 then n - 4 + i else if i < n - 2 then i - 2 else i) else i

/-- Inverts `botOrder`. It maps a position `k` in the order (low, seg, side, half) to the index of that coordinate in the
bottom step's word order, and it is the identity for `n` above 8. -/
def botBack (n k : Nat) : Nat :=
  if n ≤ 8 then (if k < n - 4 then k + 2 else if k < n - 2 then k - (n - 4) else k) else k

/-- Handles coordinate `i` of step 8 of the link, where dn_i = 1 + tp_i + rt_i is given by `eq1`. It takes a hint o with
the row o dn_i = tp_i rt_i, which fixes o when dn_i is not zero, as `merged` requires. It multiplies the running
product by dn_i and stores o at coordinate `i` of the point. -/
def mergeAt (tp rt : Pt R) (s : Lc R × Pt R) (i : Nat) : M R (Lc R × Pt R) := do
  let m ← mul O (tp i) (rt i)
  let e := eq1 O (tp i) (rt i)
  let o ← hintE O
  assertMul o e m
  let k ← mul O s.1 e
  pure (k, Tree.put s.2 i o)

/-- Runs `mergeAt` over the `n` + 6 coordinates (nib, low, seg, side, half) and requires that the product of the dn_k has
an inverse. It returns the hinted claim `dv` divided by that product, fixed by a row, and the merged point without its
four seg coordinates. -/
def merged (n : Nat) (tp rt : Pt R) (dv : Lc R) : M R (Lc R × Pt R) := do
  let s ← eachFold O (List.range (n + 6)) (one O, fun _ => []) (mergeAt O tp rt)
  let _ ← inv O s.1
  let claim ← hintE O
  assertMul claim s.1 dv
  pure (claim, cat n s.2 (frm (n + 4) s.2))

/-- Adds the rows that require the product over b < 4 of (1 + rb_b x_b) to equal `claim`. -/
def tableRows (rb : Pt R) (x : List (Lc R)) (claim : Lc R) : M R Unit := do
  let f ← seq (fun b => mulAdd O (rb b) (x.getD b []) (one O)) (List.range 4)
  let a ← mul O (f.getD 0 []) (f.getD 1 [])
  let b ← mul O (f.getD 2 []) (f.getD 3 [])
  assertMul a b claim

/-- Runs step 8 of the link from the table claim (`rb`, `tp`, `rt`, `dv`). It merges the points, runs EqR_4 rounds over
the `n` + 2 merged coordinates, reads x_0 to x_3 and checks them with `tableRows`, then draws nu_0 and nu_1 and reads
Gv and Kv. After the final `sides` test it returns the point (nu_0, nu_1) followed by the round point, the half
coordinate, Gv and Kv. -/
def bases (n : Nat) (rb tp rt : Pt R) (dv : Lc R) : T R (Pt R × Lc R × Lc R × Lc R) := do
  let st ← lift (merged O n tp rt dv)
  let s ← eqRoundsD O 4 (n + 2) st
  let x ← readEs O 4
  lift (tableRows O rb x s.1)
  let nu ← chals O 2
  let gk ← readEs O 2
  let xv ← lift (mle O x nu)
  lift (sides O (s.2 n) (gk.getD 0 []) (s.2 (4 + (n - 6))) (s.2 (4 + (n - 5))) (gk.getD 1 []) xv)
  pure (cat 2 (ofList nu) s.2, s.2 (n + 1), gk.getD 0 [], gk.getD 1 [])

/-- Holds what steps 6 to 8 of the link hand on. `row` is the bit claim's row followed by its seg coordinates, `bit` is
its bit point, and `word` is its word point in the order (low, seg, side, half). `vL` and `vK` are the values VL and
VK of step 7, and `gPt`, `half`, `gVal` and `gkVal` are the point, half, Gv and Kv from `bases`. -/
structure Tail (R : Type) where
  (row bit word : Pt R)
  (vL vK : Lc R)
  gPt : Pt R
  (half gVal gkVal : Lc R)

/-- Runs steps 6 to 8 of the link, starting from the claim `pv` (P0) at the point built from `u` (pt), `pp` and `y`
(pt_12). It runs the dense product trees and the bottom step with the word coordinates reordered by `botOrder`. It
then reads VL and VK with a boundary, checks step 7 with `sides`, runs `bases`, and returns a `Tail`. -/
def roots (n : Nat) (u pp : Pt R) (y pv : Lc R) : T R (Tail R) := do
  let l ← dense O 10 6 n (pv, cat 6 u (cat 9 pp fun _ => y))
  let o ← bot O 10 (n + 2) (l.1, cat 14 l.2 fun i => l.2 (14 + botOrder n i))
  let word : Pt R := fun k => o.word (botBack n k)
  let v ← readEs O 2
  boundary O
  lift (sides O (word n) (v.getD 0 []) (word (n - 6)) (word (n - 5)) (v.getD 1 []) o.value)
  let t ← bases O n o.rb (cat 4 o.tp fun k => o.tp (4 + botBack n k))
    (cat 4 o.rt fun k => o.rt (4 + botBack n k)) o.dv
  pure ⟨cat 10 o.row (frm (n - 4) word), o.bit, word, v.getD 0 [], v.getD 1 [], t.1, t.2.1,
    t.2.2.1, t.2.2.2⟩

/-- Records the link of section 7 of specs/aggregate-inner-proof.md for `n` slot bits, from the point `xi`, whose last coordinate is the
half, and the values `ll` (LL0) and `nl` (NL0). It requires that `xi` has 12 coordinates and that `n` is at least 6,
then runs steps 1 to 5 with `horner` and `twist` and steps 6 to 8 with `roots`. It returns the claim of link 0 on the
plane block, the claim on the oracle O2, the two points and values for R5, and the claim on the table omega. -/
def verify (n : Nat) (xi : List (Lc R)) (ll nl : Lc R) : T R (Top.LinkOut R) := do
  lift (need (xi.length == 12 && decide (6 ≤ n)))
  let om ← chal O
  let v ← lift (mulAdd O om (add O ll nl) ll)
  let l ← dense O 6 7 5 (v, cat 10 (ofList xi) (cat 1 (fun _ => om) (frm 10 (ofList xi))))
  let y0 ← readSlots O
  let g ← chal O
  let h ← chal O
  let claim ← lift (horner O g h y0)
  let s ← plainRounds O 27 claim
  let d := s.2
  let pt : Pt R := fun k => if k < 6 then d (5 - k) else d k
  let sp : Pt R := fun k => d (17 - k)
  let pp : Pt R := fun k => if k < 4 then d (21 - k) else d (18 + k)
  let pv ← readE O
  let av ← readE O
  boundary O
  lift (twist O g h y0 (frm 6 l.2) (cat 6 l.2 (frm 11 l.2)) pt sp l.1 s.1 pv av)
  let t ← roots O n pt pp (pt 12) pv
  pure {
    l := {
      row := toList n (cat 4 (frm 2 t.bit) t.word)
      word := toList 10 (cat 2 (frm 4 t.row) (cat 2 t.bit (frm 8 t.row)))
      bit := toList 6 (cat 2 (frm 6 t.row) t.row)
      value := t.vL }
    kKey := toList n (cat 6 t.bit t.word), kU := toList 6 t.row, kPi := toList 8 (frm 6 t.row)
    kValue := t.vK
    gPt := toList (n + 2) t.gPt ++ [t.half], gValue := t.gVal
    gkPt := toList n t.gPt ++ [t.half], gkValue := t.gkVal
    kHalf := t.word (n + 1)
    omega := ⟨toList 11 (cat 5 sp (frm 6 pt)), toList 9 pp, av⟩ }

/-- Holds the point of link 1. `pl` is the slot point, filled with zeros, and `cw` is the nine word coordinates. `lo` is
the eq table of the first four word coordinates (16 entries), and `blk` is the first 25 entries of the eq table of the
other five. -/
structure Point (R : Type) where
  (pl cw lo blk : List (Lc R))

/-- Returns `u` and its `n` successive squares, u^(2^i) for i up to `n`, with one row for each square. -/
def squares : Nat → Lc R → M R (List (Lc R))
  | 0, u => pure [u]
  | n + 1, u => do
    let x ← sq O u
    let l ← squares n x
    pure (u :: l)

/-- Builds the point of link 1 from the challenge `u` out of the powers u^(2^i) for i up to 12. The first nine powers are
the word coordinates, and their eq tables form `lo` and `blk`. The last four powers form the slot point, filled with
zeros to `n` coordinates. -/
def point (u : Lc R) (n : Nat) : M R (Point R) := do
  let c ← squares O 12 u
  let lo ← eqFirst O (c.take 4) 16
  let blk ← eqFirst O ((c.take 9).drop 4) 25
  pure ⟨toList n (ofList (c.drop 9)), c.take 9, lo, blk⟩

/-- Returns the `n` entries of `l` that start at index `a`, or fewer if `l` ends before. -/
def cut {α : Type} (l : List α) (a n : Nat) : List α := (l.drop a).take n

/-- Returns the entries of `v` at indices 7 to 14 and 20 to 24. These indices are the blocks of the plane block that hold
digest words in the ring digest (section 1 of specs/two-layer-variants.md). -/
def pick (v : List (Lc R)) : List (Lc R) := cut v 7 8 ++ cut v 20 5

/-- Requires exactly 2,928 digest words in `g` and cuts them into 183 runs of 16: spare slot x < 16 takes runs 8x to 8x +
7 at blocks 7 to 14, and slot x < 11 also takes runs 128 + 5x to 128 + 5x + 4 at blocks 20 to 24. It sums each word
times the entry of `lo` at its place in the run, the entry of `blk` at its block, and eq at its slot on the first four
coordinates of `pl`. When `p` comes from `point`, `lo` and `blk` are the eq tables of the low four and high five
coordinates of `cw`, so the result is the value of link 1. -/
def value (g : List (Lc R)) (p : Point R) : M R (Lc R) := do
  need (g.length == 2928)
  let d ← each O (List.range 183) fun b => dot O (cut g (16 * b) 16) p.lo
  let s ← each O (List.range 11) fun k => dot O (cut d (8 * k) 8 ++ cut d (128 + 5 * k) 5) (pick p.blk)
  let t ← each O (List.range 5) fun k => dot O (cut d (8 * (11 + k)) 8) (cut p.blk 7 8)
  foldList O (s ++ t) (p.pl.take 4)

/-- Draws the challenge of link 1 and builds its point and its value from the digest words `words`. It returns that point
and two link records, each with base 7,168. Link 0 has the slot point `row` and the value of `l` with 10 word
coordinates, and link 1 has the slot point `pl` and the computed value with 9. -/
def pushLinks (n : Nat) (l : Top.BitClaim R) (words : List (Lc R)) :
    T R (Point R × List (Top.Link R)) := do
  let u ← chal O
  let p ← lift (point O u n)
  let v ← lift (value O words p)
  pure (p, [⟨l.row, 7168, 10, l.value⟩, ⟨p.pl, 7168, 9, v⟩])

/-- Computes the weight of link 1 at the bit point `ps` and the word point `pj`, and requires that they have 6 and 9
coordinates. The weight is the product over k < 6 of (1 + ps_k (1 + X^(2^k))), times eq(cw[0..4], pj[0..4]). That
product is then multiplied by the sum of eq(cw[4..9], y) eq(pj[4..9], y) over the block numbers y from 7 to 14 and
from 20 to 24. -/
def weight (p : Point R) (ps pj : List (Lc R)) : M R (Lc R) := do
  need (ps.length == 6 && pj.length == 9)
  let f := (List.range 6).map fun k => add O (one O) (scale O (ps.getD k []) (O.ck (1 ^^^ 2 ^ 2 ^ k)))
  let here ← eqFirst O (pj.drop 4) 25
  let a ← eqEval O (p.cw.take 4) (pj.take 4)
  let b ← dot O (pick p.blk) (pick here)
  prod O (f ++ [a, b])

/-- Evaluates a link's weight at the bit point `ps` and the word point `pj`. If `pj` has 10 coordinates the link is link
0, and the weight is eq(`here`, `ps` followed by `pj`). Otherwise the weight is that of link 1, given by `weight`. -/
def linkEval (p : Point R) (here ps pj : List (Lc R)) : M R (Lc R) :=
  if pj.length = 10 then eqEval O here (ps ++ pj) else weight O p ps pj

end Aggregate.Iop.Fidelity.Link
