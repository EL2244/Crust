import Aggregate.Circuit.Statement.Ball
import Aggregate.Circuit.Statement.Sponge
/-! # The slot circuit of the inner proof

This module transcribes the slot circuit of section 2 of specs/aggregate-inner-proof.md for ML-DSA-65. It fixes the
layout of a slot's words, the Keccak units and the message words W_0 to W_26. It defines the AND words that tie the
units, the hint decoding and SampleInBall together. It then sets up the builder for the rows that decode c into its
masks pos and neg and require h to have at most 55 ones. -/

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8

/-- The log of the steps of one lane: a slot's lane has 2^8 = 256 words. -/
def tl : ℕ := 8
/-- The first word of the plane block, 28 * 2^8 = 7,168. -/
def lb : ℕ := 28 * 2 ^ tl
/-- The free words of a slot, in the order in which the builder takes them. -/
def fr : List ℕ := freeWords tl 240
/-- The free word of rank `i` in `fr`, or 0 past its end. -/
def fw (i : ℕ) : ℕ := fr.getD i 0
/-- The slot word of lane `l` at step `t`, which is 256 l + t. -/
def st (l t : ℕ) : ℕ := l * 2 ^ tl + t
/-- The carry word of w1 group `g`, which is the free word of rank `g`. The builder takes these carry words first. -/
def cw (g : ℕ) : ℕ := fw g
/-- The selector word, the free word of rank 454. It is all ones for a message of 72 bytes or more, and zero otherwise. -/
def selW : ℕ := fw 454
/-- The selected input of unit 1 in lane `l`, the free word of rank 455 + l. -/
def tselW (l : ℕ) : ℕ := fw (455 + l)
/-- Lane `l` of the selected mu, the free word of rank 480 + l. -/
def xmuW (l : ℕ) : ℕ := fw (480 + l)
/-- The rank of the first free word taken by the rows that decode c into its masks and count the ones of h. -/
def b3First : ℕ := 488
/-- The step of unit 0's last state, 23. -/
def tMu : ℕ := 23
/-- The step of unit 8's last state, 215, whose lanes 0 to 5 hold c~. -/
def tCt : ℕ := 215
/-- The step of unit 9's last state, 239. -/
def tXof : ℕ := 239
/-- The step of unit 1's last state, 47. -/
def tU : ℕ := 47
/-- The slot word at index `g mod 16` of plane block 25 + 6 k + 4, with k = `g / 16`. That block holds bits 1 to 4 of k'
for polynomial k. -/
def jw (g : ℕ) : ℕ := lb + (16 * (25 + 6 * (g / 16) + 4) + g % 16)
/-- The slot word at index `g mod 16` of plane block 25 + 6 k + 5, with k = `g / 16`. That block holds bit 0 of k', x, h_k
and bit 16 of v' for polynomial k. -/
def mw (g : ℕ) : ℕ := lb + (16 * (25 + 6 * (g / 16) + 5) + g % 16)
/-- Word `i` of plane block 63, at slot word 7,168 + 1,008 + i. Words 0 to 7 of that block hold tr. -/
def trW (i : ℕ) : ℕ := lb + (1008 + i)

/-- The layout of the SampleInBall rows. Its stream is lanes 0 to 16 of unit 9's last state, then lanes 0 to 15 of unit
1's last state. Its other word groups start at free words 96, 128, 160, 181, 293 and 300, it has the single words 452
and 453, and its output starts at step 240. -/
def sL : SibLayout8 where
  xof i := if i.val < 17 then st i.val tXof else st (i.val - 17) tU
  d i := fw (96 + i.val)
  cw i := fw (128 + i.val)
  th i := fw (160 + i.val)
  sw i := fw (181 + i.val)
  jb i := fw (293 + i.val)
  eq i := fw (300 + i.val)
  col := fw 452
  sp := fw 453
  sibOut := 2 ^ tl - 16

/-- The padded bytes of a message M'. They are M', the byte 0x1F, then zeros up to n bytes, and 0x80 is XORed into byte n
- 1. Here n is 72 for M' of at most 71 bytes, and 208 for longer M' up to 207 bytes. -/
def msgPad (m : List Octet) : List Octet :=
  let n := (64 + m.length + 1 + 135) / 136 * 136 - 64
  (List.range n).map fun p => Fin.ofNat 256
    ((if p < m.length then (m.getD p 0).val else if p = m.length then 0x1f else 0) ^^^ (if p + 1 = n then 0x80 else 0))

/-- Cuts a byte list into little-endian words of 8 bytes each. The last word may take fewer bytes. -/
def chunks8 : List Octet → List W
  | [] => []
  | b :: rest => leWord ((b :: rest).take 8) :: chunks8 ((b :: rest).drop 8)
termination_by m => m.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- The 27 words W_0 to W_26 of a message. W_0 to W_25 are the padded bytes, filled with zero words to 26. W_26 is all
ones if M' has more than 71 bytes, and zero otherwise. -/
def selWords (m : List Octet) : List W :=
  let w := chunks8 (msgPad m)
  (w ++ List.replicate (26 - w.length) 0).take 26 ++ [if 71 < m.length then ones else 0]

/-- Word `i` of `selWords m`, or 0 past its end. -/
def sw (m : List Octet) (i : ℕ) : W := (selWords m).getD i 0

/-- Unit 0 absorbs one block: the 8 words of tr, then the constants W_0 to W_8. -/
def u0 (m : List Octet) : List Call :=
  spongeUnits tl 0 ((List.range 8).map (fun i => wd (trW i)) ++ (List.range 9).map (fun i => kc (sw m i)))
/-- Unit 1 runs from step 24 with the round constants. Its input lane `l` is the selected input XOR the constant W_(9 + l)
for l < 17, and the selected input alone above. -/
def u1 (m : List Octet) : Call :=
  ⟨24, Zerocheck.RC, fun l => wd (tselW l.val) ^^^ kc (if l.val < 17 then sw m (9 + l.val) else 0)⟩

section Glue
/-- The complement of the word `jw g`. -/
def gJx (g : ℕ) : WordExpr := wd (jw g) ^^^ kc ones
/-- The word `mw g` as an expression. -/
def gMx (g : ℕ) : WordExpr := wd (mw g)
/-- The carry word `cw g` as an expression. -/
def gCx (g : ℕ) : WordExpr := wd (cw g)
/-- The bits of `gMx g` under the mask `N2`. -/
def gxx (g : ℕ) : WordExpr := (gMx g).mask N2
/-- The bits of the carry word `gCx g` under the mask `N8`. -/
def gxh (g : ℕ) : WordExpr := (gCx g).mask N8
/-- The carry input of group `g`. It is the XOR of the carry under `N7` rotated by 1, the word `mw g` under `N0`, that
word under `N4` rotated by -2, the constant `N0`, and `gxh g` rotated by -3. -/
def gcin (g : ℕ) : WordExpr :=
  ((gCx g).mask N7).rot 1 ^^^ (gMx g).mask N0 ^^^ ((gMx g).mask N4).rot (-2) ^^^ kc N0 ^^^ (gxh g).rot (-3)
/-- The first AND word of group `g`. Under a full mask it requires that (`gJx g` under `N7` XOR `gxx g` rotated by 2) AND
(`gcin g` under `N7` XOR `gMx g` under `N4` rotated by 1) equals the carry word. -/
def row1W (g : ℕ) : AndW :=
  pushW ((gJx g).mask N7 ^^^ (gxx g).rot 2) ((gcin g).mask N7 ^^^ ((gMx g).mask N4).rot 1) (gCx g) ones
/-- The expression `gxx g` rotated by -1, XOR `gxx g`. -/
def gAx (g : ℕ) : WordExpr := (gxx g).rot (-1) ^^^ gxx g
/-- The XOR of the carry under `N4` rotated by -2, `gJx g` under `N8` rotated by -2, and the constant `N3`. -/
def gBx (g : ℕ) : WordExpr := ((gCx g).mask N4).rot (-2) ^^^ ((gJx g).mask N8).rot (-2) ^^^ kc N3
/-- The AND word of the group pair `p`. It requires that (`gAx` of 2 p XOR `gAx` of 2 p + 1 rotated by 2) AND (the same
with `gBx`) is zero under a full mask. -/
def row2W (p : ℕ) : AndW :=
  pushW (gAx (2 * p) ^^^ (gAx (2 * p + 1)).rot 2) (gBx (2 * p) ^^^ (gBx (2 * p + 1)).rot 2) (kc 0) ones
/-- Lane `g` of w1, the XOR of `gJx g`, `gcin g`, and `gxh g` rotated by -3, -2, -1 and 0. -/
def w1x (g : ℕ) : WordExpr :=
  gJx g ^^^ gcin g ^^^ (gxh g).rot (-3) ^^^ (gxh g).rot (-2) ^^^ (gxh g).rot (-1) ^^^ gxh g
/-- The 144 AND words that compute w1 from k', x and h: for each pair `p` below 48, the first words of groups 2 p and 2 p
+ 1, then `row2W p`. -/
def glueAnds : List AndW := (List.range 48).flatMap fun p => [row1W (2 * p), row1W (2 * p + 1), row2W p]
end Glue

/-- Units 2 to 8 absorb the 8 lanes of the selected mu, then the 96 lanes of w1, padded for 832 bytes. They compute c~. -/
def u2 : List Call :=
  spongeUnits tl 2 (padL ((List.range 8).map (fun l => wd (xmuW l)) ++ (List.range 96).map w1x) 832)
/-- Unit 9 absorbs c~, lanes 0 to 5 of unit 8's last state, padded for 48 bytes. Its output starts SampleInBall's stream. -/
def u3 : List Call := spongeUnits tl 9 (padL ((List.range 6).map fun l => wd (st l tCt)) 48)

/-- Generic row 0 requires 0 AND 0 = the selector word XOR the constant W_26. So the selector equals W_26. -/
def row0 (m : List Octet) : List AndW := push [] (kc 0) (kc 0) (wd selW ^^^ kc (sw m 26)) ones

/-- The first 25 of these 34 AND words make word `tselW l` equal lane `l` of unit 0's last state if word `selW` is all
ones, and of unit 9's last state if it is zero. The next 8 make word `xmuW l` equal lane `l` of unit 1's last state if
word `selW` is all ones, and of unit 0's last state if it is zero. The last forces bits 56 to 62 of word `sL.dW 15` to
one if word `selW` is all ones, which keeps SampleInBall within the first 136 bytes of its stream. -/
def selAnds : List AndW :=
  ((List.range 25).map fun l => pushW (wd selW) (wd (st l tXof) ^^^ wd (st l tMu)) (wd (tselW l) ^^^ wd (st l tXof)) ones) ++
  ((List.range 8).map fun l => pushW (wd selW) (wd (st l tMu) ^^^ wd (st l tU)) (wd (xmuW l) ^^^ wd (st l tMu)) ones) ++
  [pushW (wd selW) (wd (sL.dW 15) ^^^ kc (0x7f#64 <<< 56)) (kc 0) (0x7f#64 <<< 56)]

/-- The AND words before the rows that decode c and count the ones of h. They are `row0`, the glue, the selector's words
and the SampleInBall words. The three linear constraints of the SampleInBall layout then apply to them in turn, each
with the argument 49. -/
def andsA (m : List Octet) : List AndW :=
  linear (linear (linear (row0 m ++ glueAnds ++ selAnds ++ sibAnds8 sL) (linCol sL.proj) 49) (linSp sL.proj) 49)
    (linSign sL.proj) 49

/-- The builder's state for the rows that decode c and count the ones of h. `ands` holds the AND words so far, and `nx`
the rank of the next free word. `pool` holds a word being filled with bit fields and its next free bit, and `pend` a
pending packed entry. -/
structure Cx where
  ands : List AndW
  nx : ℕ
  pool : Option (ℕ × ℕ)
  pend : Option (ℕ × WordExpr × WordExpr × WordExpr × W)

/-- Takes the free word of rank `nx` and advances `nx` by one. -/
def Cx.word (c : Cx) : ℕ × Cx := (fw c.nx, { c with nx := c.nx + 1 })
/-- Takes `n` bits of the pooled word and returns the word, the field's mask and its offset. If the pooled word lacks
room, or there is none, it takes a new free word and places the field at bit 0. -/
def Cx.bits (c : Cx) (n : ℕ) : (ℕ × W × ℕ) × Cx :=
  match c.pool with
  | some (j, at_) =>
    if at_ + n ≤ 64 then ((j, low n <<< at_, at_), { c with pool := some (j, at_ + n) })
    else let (j', c') := c.word; ((j', low n, 0), { c' with pool := some (j', n) })
  | none => let (j', c') := c.word; ((j', low n, 0), { c' with pool := some (j', n) })
/-- The bits of word `j` under `field`, rotated by -`rot` so that the field starts at bit 0. -/
def view (j : ℕ) (field : W) (rot : ℕ) : WordExpr := ((wd j).mask field).rot (-(rot : ℤ))
/-- Defines the field `f` = (word, mask, rotation) by one AND entry stating that `a` AND `b` equals the field's view XOR
`r`, under the mask rotated right by the rotation. It returns the view of the field and the builder with the entry
appended. -/
def Cx.dfn (c : Cx) (f : ℕ × W × ℕ) (a b r : WordExpr) : WordExpr × Cx :=
  let m := f.2.1.rotateRight f.2.2
  (view f.1 f.2.1 f.2.2, { c with ands := push c.ands a b (view f.1 f.2.1 f.2.2 ^^^ r) m })
/-- Allocates the next word of the builder and returns the field that covers mask `m` of that word with rotation 0,
together with the updated builder. -/
def Cx.full (c : Cx) (m : W) : (ℕ × W × ℕ) × Cx := let (j, c') := c.word; ((j, m, 0), c')
/-- Appends the pending pooled AND entry, if there is one, to the list of AND entries and clears it. Otherwise it returns
the builder unchanged. -/
def Cx.flush (c : Cx) : Cx :=
  match c.pend with
  | some (_, a, b, cc, m) => { c with ands := push c.ands a b cc m, pend := none }
  | none => c
/-- Defines the field `f` like `Cx.dfn` and returns its view, but collects consecutive fields of one word in a single
pending AND entry. It first flushes a pending entry that belongs to another word. It then XORs `a`, `b` and `r`, each
masked and rotated to the field's place, into the pending entry, XORs the word's field unrotated into the result side,
and adds the field to the entry's mask. -/
def Cx.dfnP (c : Cx) (f : ℕ × W × ℕ) (a b r : WordExpr) : WordExpr × Cx :=
  let (j, field, rot) := f
  let m := field.rotateRight rot
  let c := match c.pend with | some p => if p.1 ≠ j then c.flush else c | none => c
  let p := c.pend.getD (j, kc 0, kc 0, kc 0, 0)
  let p := (j, p.2.1 ^^^ (a.mask m).rot rot, p.2.2.1 ^^^ (b.mask m).rot rot,
    p.2.2.2.1 ^^^ (wd j).mask field ^^^ (r.mask m).rot rot, p.2.2.2.2 ||| field)
  (view j field rot, { c with pend := some p })

/-- Builds an expression whose value is bit `t` of `e` copied to every set bit of `mask`. It walks the terms of `e` in
order and adds the constant's bit `t` as the constant `mask` or 0. -/
def spreadExpr (e : WordExpr) (t : ℕ) (mask : W) : WordExpr :=
  e.terms.foldl (fun o term => match term with
    | .rot word mm r => let b := (t + 64 - r % 64) % 64; if mm.getLsbD b then o ^^^ sp word b mask else o
    | .spread word bit mm => if mm.getLsbD t then o ^^^ sp word bit mask else o)
    (if e.konst.getLsbD t then kc mask else kc 0)

/-- Gives, under the mask `on`, the indicator that the two bits (a, b) encode the value `x` = a + 2 b, where word `q`
holds a AND b. For `x` = 0, 1, 2 and 3 it is (1 + a)(1 + b), a(1 + b), b(1 + a) and a b, written linearly in `a`, `b`
and `q`. -/
def onehot2 (a b : WordExpr) (q x : ℕ) (on : W) : WordExpr :=
  (match x with
    | 0 => kc on ^^^ a ^^^ b ^^^ wd q
    | 1 => a ^^^ wd q
    | 2 => b ^^^ wd q
    | _ => wd q).mask on

/-- The address of the first word of block 62 of the plane block. Planes 2 and 3 of that block hold the masks `pos` and
`neg` of c. -/
def cBase : ℕ := lb + 16 * 62
/-- The bits that the decoding of c writes in a word of block 62: planes 2 and 3 of every nibble. -/
def uMask : W := 0xcccccccccccccccc#64
/-- The rotations 0 and 2, which place two copies of `uMask` in one word without overlap. The decoding uses them to handle
two sampling steps, or two target words, in one entry. -/
def rots : List ℕ := [0, 2]

/-- Folds `f` over the list `l` from the left, starting at state `s`. It is a left fold with the state argument placed
before the function. -/
def foldS {α σ : Type} (l : List α) (s : σ) (f : σ → α → σ) : σ := l.foldl f s

/-- Adds the rows that decode c from SampleInBall's 49 positions and signs into the masks `pos` and `neg` of block 62. It
builds one-hot words for the high and low nibble of each position, splits the low nibble by sign, and forms running
sums of products for each of the 16 target words. It then ties each target word to its sum by linear rows, packing two
target words into one entry, and returns the resulting builder. -/
def decode (c0 : Cx) : Cx :=
  let on := low 49
  let p := fun b : ℕ => wd (sL.sibOut + b)
  let s := wd (sL.sibOut + 8)
  let (f, c) := c0.full on
  let (_, c) := c.dfn f (p 4) (p 5) (kc 0)
  let q45 := f.1
  let (f, c) := c.full on
  let (_, c) := c.dfn f (p 6) (p 7) (kc 0)
  let q67 := f.1
  let o45 := fun x => onehot2 (p 4) (p 5) q45 x on
  let o67 := fun y => onehot2 (p 6) (p 7) q67 y on
  let (hiA, c) := foldS ((List.range 3).flatMap fun y => (List.range 3).map fun x => (x, y)) ([], c) fun (acc, c) (x, y) =>
    let (f, c) := c.full on
    let (_, c) := c.dfn f (o45 x) (o67 y) (kc 0)
    (acc ++ [(x + 4 * y, f.1)], c)
  let hiF := fun (acc : List (ℕ × ℕ)) (h : ℕ) => ((acc.find? (·.1 = h)).map (·.2)).getD 0
  let (hiB, c) := foldS (List.range 3) (hiA, c) fun (acc, c) y =>
    let (f, c) := c.full on
    let e := (List.range 3).foldl (fun a x => a ^^^ wd (hiF acc (x + 4 * y))) (o67 y)
    let (_, c) := c.dfn f (kc 0) (kc 0) e
    (acc ++ [(3 + 4 * y, f.1)], c)
  let (hi, c) := foldS (List.range 4) (hiB, c) fun (acc, c) x =>
    let (f, c) := c.full on
    let e := (List.range 3).foldl (fun a y => a ^^^ wd (hiF acc (x + 4 * y))) (o45 x)
    let (_, c) := c.dfn f (kc 0) (kc 0) e
    (acc ++ [(x + 12, f.1)], c)
  let hiW := hiF hi
  let (f, c) := c.full on
  let (_, c) := c.dfn f (p 0) (p 1) (kc 0)
  let q01 := f.1
  let (f, c) := c.full on
  let (_, c) := c.dfn f (p 2) (p 3) (kc 0)
  let q23 := f.1
  let o01 := fun x => onehot2 (p 0) (p 1) q01 x on
  let o23 := fun y => onehot2 (p 2) (p 3) q23 y on
  let (s1, c) := foldS (List.range 3) ([], c) fun (acc, c) x =>
    let (f, c) := c.full on
    let (v, c) := c.dfn f (o01 x) s (kc 0)
    (acc ++ [v], c)
  let s1 := s1 ++ [(List.range 3).foldl (fun a x => a ^^^ s1.getD x (kc 0)) s]
  let o01s := fun (x sg : ℕ) => if sg = 1 then s1.getD x (kc 0) else o01 x ^^^ s1.getD x (kc 0)
  let usedBits := (List.range 64).filter fun b => uMask.getLsbD b
  let (lo, c) := foldS (List.range 25) ([], c) fun (acc, c) grp =>
    let steps := (List.range 2).filter fun i => 2 * grp + i < 49
    let abf := steps.foldl (fun (abf : WordExpr × WordExpr × W) i =>
      let t := 2 * grp + i
      let r := rots.getD i 0
      let at_ := fun bb : ℕ => (1#64) <<< ((bb + r) % 64)
      let mx := fun (x sg : ℕ) => usedBits.foldl (fun a bb => if (bb / 4) % 4 = x ∧ bb % 4 - 2 = sg then a ||| at_ bb else a) 0#64
      let my := fun y : ℕ => usedBits.foldl (fun a bb => if (bb / 4) / 4 = y then a ||| at_ bb else a) 0#64
      let field := usedBits.foldl (fun a bb => a ||| at_ bb) abf.2.2
      let a := (List.range 4).foldl (fun a x => (List.range 2).foldl (fun a sg =>
        if mx x sg ≠ 0 then a ^^^ spreadExpr (o01s x sg) t (mx x sg) else a) a) abf.1
      let b := (List.range 4).foldl (fun b y => if my y ≠ 0 then b ^^^ spreadExpr (o23 y) t (my y) else b) abf.2.1
      (a, b, field)) (kc 0, kc 0, 0#64)
    let (f, c) := c.full abf.2.2
    let (_, c) := c.dfn f abf.1 abf.2.1 (kc 0)
    (acc ++ [f.1], c)
  let (c, lin) := foldS (List.range 16) (c, (none : Option (WordExpr × W))) fun (c, lin) w =>
    let wj := cBase + w
    let (prev, c) := foldS (List.range 25) ((none : Option ℕ), c) fun (prev, c) grp =>
      let a := (List.range 2).foldl (fun a i =>
        let t := 2 * grp + i
        if t < 49 then a ^^^ sp (hiW w) t (uMask.rotateLeft (rots.getD i 0)) else a) (kc 0)
      let (f, c) := c.full ones
      let (_, c) := c.dfn f a (wd (lo.getD grp 0)) (match prev with | some q => wd q | none => kc 0)
      (some f.1, c)
    let last := prev.getD 0
    let fold := rots.foldl (fun e r => e ^^^ ((wd last).mask (uMask.rotateLeft r)).rot (-(r : ℤ))) (kc 0)
    let e := (wd wj).mask uMask ^^^ fold
    match lin with
    | some (pe, pm) =>
      if pm = uMask then (c, some (pe ^^^ e.rot 2, pm ||| uMask.rotateLeft 2))
      else ({ c with ands := push c.ands (kc 0) (kc 0) pe pm }, some (e, uMask))
    | none => (c, some (e, uMask))
  match lin with
  | some (pe, pm) => { c with ands := push c.ands (kc 0) (kc 0) pe pm }
  | none => c

/-- The number of terms of the expression `e`, which is the count that `commit` compares with 24. -/
def nTerms (e : WordExpr) : ℕ := e.terms.length

/-- Returns `e` unchanged if it has at most 24 terms. Otherwise it allocates a new word, fixes it to `e` by a linear row,
and returns that word's view. -/
def commit (c : Cx) (e : WordExpr) : WordExpr × Cx :=
  if nTerms e ≤ 24 then (e, c) else let (f, c) := c.full ones; c.dfn f (kc 0) (kc 0) e

/-- The 24 lane expressions that hold the 1,536 hint bits. Each lane packs the hint planes of four plane-block words,
rotated by 0 to 3. -/
def hintLanes : List WordExpr :=
  (List.range 24).map fun k => (List.range 4).foldl (fun e r => if r = 0 then (wd (mw (4 * k))).mask N4
    else e ^^^ ((wd (mw (4 * k + r))).mask N4).rot r) (kc 0)

/-- Performs one carry-save step on column `wt`, after appending an empty column if `wt` is the last one. It runs a full
adder on the first three entries, or a half adder if the column has exactly two, and it adds no row for fewer entries.
The carry goes to the end of column `wt + 1`, and the sum passes through `commit` to the end of column `wt`. -/
def csaStep (c : Cx) (col : List (List WordExpr)) (wt : ℕ) : Cx × List (List WordExpr) :=
  let cur := col.getD wt []
  let col := if col.length = wt + 1 then col ++ [[]] else col
  match cur with
  | a :: b :: cc :: rest =>
    let (f, c) := c.full ones
    let (cy, c) := c.dfn f (a ^^^ cc) (b ^^^ cc) cc
    let col := col.modify (wt + 1) (· ++ [cy])
    let (sm, c) := commit c (a ^^^ b ^^^ cc)
    (c, col.set wt (rest ++ [sm]))
  | [a, b] =>
    let (f, c) := c.full ones
    let (cy, c) := c.dfn f a b (kc 0)
    let col := col.modify (wt + 1) (· ++ [cy])
    let (sm, c) := commit c (a ^^^ b)
    (c, col.set wt [sm])
  | _ => (c, col)

/-- The number of columns from `wt` upward together with the number of their entries. -/
def csaLoad (col : List (List WordExpr)) (wt : ℕ) : ℕ := ((col.drop wt).map fun l => l.length + 1).sum

theorem csaLoad_succ (col : List (List WordExpr)) (wt : ℕ) (h : wt < col.length) :
    csaLoad col wt = (col.getD wt []).length + 1 + csaLoad col (wt + 1) := by
  rw [csaLoad, List.drop_eq_getElem_cons h, List.map_cons, List.sum_cons, List.getD_eq_getElem _ _ h, csaLoad]

theorem csaLoad_carry (cy : WordExpr) (x : List WordExpr) : ∀ (wt : ℕ) (col : List (List WordExpr)), wt + 1 < col.length →
    csaLoad ((col.modify (wt + 1) (· ++ [cy])).set wt x) (wt + 1) = csaLoad col (wt + 1) + 1
  | 0, a :: b :: col, _ => by simp [csaLoad]; omega
  | wt + 1, a :: col, h => by simpa [csaLoad] using csaLoad_carry cy x wt col (by simpa using h)

/-- A step on a column of two or more entries shortens it and leaves it non-empty. It leaves a column above, and above
column `wt` it adds one entry and at most one column. -/
theorem csaStep_load (c : Cx) (col : List (List WordExpr)) (wt : ℕ) (h2 : 2 ≤ (col.getD wt []).length) :
    ((csaStep c col wt).2.getD wt []).length < (col.getD wt []).length ∧ 1 ≤ ((csaStep c col wt).2.getD wt []).length ∧
    wt + 1 < (csaStep c col wt).2.length ∧
    csaLoad (csaStep c col wt).2 (wt + 1) = csaLoad col (wt + 1) + 1 + if col.length = wt + 1 then 1 else 0 := by
  have hwt : wt < col.length := by
    by_contra hc
    rw [List.getD_eq_default _ _ (by omega)] at h2
    simp at h2
  obtain ⟨E, hE⟩ : ∃ E, (if col.length = wt + 1 then col ++ [[]] else col) = E := ⟨_, rfl⟩
  have hl : wt + 1 < E.length ∧ csaLoad E (wt + 1) = csaLoad col (wt + 1) + if col.length = wt + 1 then 1 else 0 := by
    rw [← hE]; split_ifs with hh
    · simp [csaLoad, ← hh]
    · exact ⟨by omega, rfl⟩
  have shape : ∃ cy x, (csaStep c col wt).2 = (E.modify (wt + 1) (· ++ [cy])).set wt x ∧
      x.length < (col.getD wt []).length ∧ 1 ≤ x.length := by
    unfold csaStep
    rw [← hE]
    generalize col.getD wt [] = cur at h2 ⊢
    rcases cur with _ | ⟨a, _ | ⟨b, _ | ⟨cc, rest⟩⟩⟩
    · simp at h2
    · simp at h2
    · exact ⟨_, _, rfl, by simp, by simp⟩
    · exact ⟨_, _, rfl, by simp, by simp⟩
  obtain ⟨cy, x, e, hx, hx'⟩ := shape
  have g : ((E.modify (wt + 1) (· ++ [cy])).set wt x).getD wt [] = x := by
    rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
  rw [e, g, csaLoad_carry cy x wt E hl.1, hl.2]
  exact ⟨hx, hx', by simpa using hl.1, by omega⟩

/-- Repeats `csaStep` on column `wt` while it holds at least two expressions. -/
def csaCol (c : Cx) (col : List (List WordExpr)) (wt : ℕ) : Cx × List (List WordExpr) :=
  if 2 ≤ (col.getD wt []).length then csaCol (csaStep c col wt).1 (csaStep c col wt).2 wt else (c, col)
termination_by (col.getD wt []).length
decreasing_by exact (csaStep_load c col wt ‹_›).1

/-- After the pass over column `wt`, less lies above it than lay in it and above it before. -/
theorem csaCol_load (c : Cx) (col : List (List WordExpr)) (wt : ℕ) (h : wt < col.length) :
    csaLoad (csaCol c col wt).2 (wt + 1) < csaLoad col wt := by
  have key : csaLoad (csaCol c col wt).2 (wt + 1) ≤
      (col.getD wt []).length - 1 + csaLoad col (wt + 1) + if col.length = wt + 1 then 1 else 0 := by
    clear h
    fun_induction csaCol c col wt with
    | case1 c col h2 ih =>
      obtain ⟨a, b, d, e⟩ := csaStep_load c col wt h2
      rw [if_neg (by omega), e] at ih
      omega
    | case2 => dsimp only; omega
  by_cases h2 : 2 ≤ (col.getD wt []).length
  · rw [csaLoad_succ col wt h]; split_ifs at key <;> omega
  · rw [csaCol, if_neg h2, csaLoad_succ col wt h]; dsimp only; omega

/-- Runs `csaCol` on each column from `wt` upward, including the columns that carries create. It stops after the last
column. -/
def csaAll (c : Cx) (col : List (List WordExpr)) (wt : ℕ) : Cx × List (List WordExpr) :=
  if wt < col.length then csaAll (csaCol c col wt).1 (csaCol c col wt).2 (wt + 1) else (c, col)
termination_by csaLoad col wt
decreasing_by exact csaCol_load c col wt ‹_›

/-- Adds the low half and the high half, each of `width / 2` bits, of every bit-sliced word of `num` by a ripple-carry
adder over its bit weights. The adder uses pooled fields. It returns the sum words with the final carry appended. -/
def foldHalf (c : Cx) (num : List WordExpr) (width : ℕ) : Cx × List WordExpr :=
  let hf := width / 2
  let lm := low hf
  let (c, out, carry) := foldS (List.range num.length) (c, ([] : List WordExpr), (none : Option WordExpr)) fun (c, out, carry) i =>
    let a := (num.getD i (kc 0)).mask lm
    let b := ((num.getD i (kc 0)).mask (lm <<< hf)).rot (-(hf : ℤ))
    let ((sm, cy), c) := match carry with
      | none => let (f, c) := c.bits hf; let (cy, c) := c.dfnP f a b (kc 0); ((a ^^^ b, cy), c)
      | some cc => let (f, c) := c.bits hf; let (cy, c) := c.dfnP f (a ^^^ cc) (b ^^^ cc) cc; ((a ^^^ b ^^^ cc, cy), c)
    let (f, c) := c.bits hf
    let (v, c) := c.dfnP f (kc 0) (kc 0) sm
    (c, out ++ [v], some cy)
  (c, out ++ [carry.getD (kc 0)])

/-- Adds the rows that require the hint h to have at most 55 ones. The hint lanes pass through the carry-save tree and six
halvings to a single binary count. A chain of rows computes the borrow bits of 55 minus the count, and a final row
requires the last borrow bit to be zero. -/
def count (c0 : Cx) : Cx :=
  let c := { c0 with pool := none }
  let (c, col) := csaAll c [hintLanes] 0
  let num := col.map fun l => l.headD (kc 0)
  let (c, num) := foldS [64, 32, 16, 8, 4, 2] (c, num) fun (c, num) w => foldHalf c num w
  let omega := 55
  let (borrow, c) := foldS (List.range num.length) ((none : Option WordExpr), c) fun (borrow, c) i =>
    let x := num.getD i (kc 0)
    let om := (omega / 2 ^ i) % 2 = 1
    match borrow with
    | none => (if om then none else some x, c)
    | some b =>
      let (f, c) := c.bits 1
      let (v, c) := if om then c.dfnP f x b (kc 0) else c.dfnP f (x ^^^ kc 1) (b ^^^ kc 1) (kc 1)
      (some v, c)
  let c := c.flush
  { c with ands := push c.ands (kc 0) (kc 0) (borrow.getD (kc 0)) 1 }

/-- The AND entries of the decoding of c, followed by those of the hint count. Both are built from an empty list, the
count starting at the first word after the decoding's words. They do not depend on the message. -/
def b3Ands : List AndW :=
  (decode ⟨[], b3First, none, none⟩).ands ++ (count ⟨[], (decode ⟨[], b3First, none, none⟩).nx, none, none⟩).ands

/-- The AND words that decode the challenge c into its masks `pos` and `neg`, in planes 2 and 3 of block 62 of the plane
block. `decode` builds them from an empty list, with fresh words numbered from `b3First`. They do not depend on the
message, and `b3Ands` lists them first. -/
def decodeAnds : List AndW := (decode ⟨[], b3First, none, none⟩).ands
/-- The AND words of the count that requires the hint h to have at most 55 ones among its 1,536 bits. `count` builds them
from an empty list, with fresh words numbered from the first word after the decoding's. They do not depend on the
message, and `b3Ands` lists them after `decodeAnds`. -/
def countAnds : List AndW := (count ⟨[], (decode ⟨[], b3First, none, none⟩).nx, none, none⟩).ands

/-- All AND entries of the slot circuit for message `m`: the entries `andsA m`, followed by `b3Ands`. Only the first part
takes the message as an argument. -/
def ands (m : List Octet) : List AndW := andsA m ++ b3Ands

/-- The slot circuit for the message bytes `m`. It holds the number `tl` of step bits in a word's index and the calls of
the Keccak permutation in order: those of `u0 m`, the call `u1 m`, then those of `u2` and `u3`. Its generic rows come
from `ands m` by `pairUp`, two AND entries to a row. -/
def slotCirc (m : List Octet) : CCirc := ⟨tl, u0 m ++ [u1 m] ++ u2 ++ u3, pairUp (ands m)⟩

end Aggregate.Circuit.Rounds.Circ.Slot
