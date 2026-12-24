import Aggregate.Circuit.Statement.Gates
/-! # The SampleInBall rows of the slot circuit

This module defines a word layout for SampleInBall
on 136 stream bytes and the AND words of the last of four steps (section 2 of specs/aggregate-inner-proof.md, the slot circuit). `Ball.lean` builds the first
three on 264 bytes. The steps are
acceptance of the stream bytes, thermometer tables, an inverse butterfly network over the stream words, and the
shuffle in Floyd's form, with eight position planes and the rows of each bin. This module also defines three linear
constraints, on the parity of each step's hits, on the prefix parities of the sign bits and on the sign plane, and the
multiset of 49 (position, sign) pairs that the output planes hold. The statement `SibSound8` of `Ball.lean` claims that, for a layout
whose words are all distinct, the rows of all four steps and these constraints force SampleInBall to end within 264 bytes and the output
planes to hold its pairs. -/

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

/-- The word with the byte value 1 in each of its eight bytes. Multiplying a byte constant by `B0` repeats that byte in
every byte of the word. -/
def B0 : W := 0x0101010101010101#64

/-- The word indices that the SampleInBall rows use. `xof` holds the 17 lanes of the stream, `d` the 16 counter words,
`cw` the 16 carry words, `th` the 9 words of thermometer tables, `sw` the 48 switch words, `jb` the 7 words of
accepted bytes, and `eq` the 152 words of the shuffle (8 levels for each of 19 bins). `col` holds the collision bits,
`sp` the prefix parities of the signs, and `sibOut` is the first of the 9 output planes. -/
structure SibLayout where
  xof : Fin 17 → ℕ
  d : Fin 16 → ℕ
  cw : Fin 16 → ℕ
  th : Fin 9 → ℕ
  sw : Fin 48 → ℕ
  jb : Fin 7 → ℕ
  eq : Fin 152 → ℕ
  col : ℕ
  sp : ℕ
  sibOut : ℕ

namespace SibLayout

variable (L : SibLayout)

/-- The index of stream lane `i`, or 0 when `i` is 17 or more. -/
def xofW (i : ℕ) : ℕ := if h : i < 17 then L.xof ⟨i, h⟩ else 0
/-- The index of word `i` of the accepted bytes, or 0 when `i` is 7 or more. -/
def jbW (i : ℕ) : ℕ := if h : i < 7 then L.jb ⟨i, h⟩ else 0
/-- The index of shuffle word `i`, or 0 when `i` is 152 or more. -/
def eqW (i : ℕ) : ℕ := if h : i < 152 then L.eq ⟨i, h⟩ else 0

end SibLayout

/-- The steps of the shuffle that go to bins 16, 17 and 18, one list for each bin. The run of step t has t bits, and the
runs of a list follow one another from offset 0. -/
def placeRest : List (List ℕ) := [[32, 15, 14, 3], [13, 12, 11, 10, 9, 8, 1], [7, 6, 5, 4, 2]]

/-- The triples (step, bin, offset) for the steps of `placeRest`. Entry `i` of list `b` gets bin 16 + b and the offset
equal to the sum of the steps before it in that list. -/
def placeRestTab : List (ℕ × ℕ × ℕ) :=
  (List.range 3).flatMap fun b =>
    let l := placeRest.getD b []
    (List.range l.length).map fun i => (l.getD i 0, 16 + b, ((l.take i).sum))

/-- The bin and offset of the run of shuffle step `t`. Steps 33 to 48 start bin 48 - t at offset 0, steps 16 to 31 sit in
bin t - 16 at offset 64 - t, and the other steps come from `placeRestTab`. Step 0 and steps that appear nowhere give
(0, 0). -/
def place (t : ℕ) : ℕ × ℕ :=
  if 33 ≤ t ∧ t ≤ 48 then (48 - t, 0)
  else if 16 ≤ t ∧ t ≤ 31 then (t - 16, 64 - t)
  else match placeRestTab.find? (fun e => e.1 == t) with
    | some e => (e.2.1, e.2.2)
    | none => (0, 0)

/-- The lower position of switch `s` at stage `l` of the butterfly network, namely (s / 2^l) 2^(l+1) + s mod 2^l. -/
def lowerPos (l s : ℕ) : ℕ := (s / 2 ^ l) * 2 ^ (l + 1) + s % 2 ^ l

/-- The AND word and byte that carry the switch at lower position `pos` of stage `l`. With w = pos / 8, a stage below 3
uses word w / 2 and byte pos mod 8, plus 2^l when w is odd. A later stage, with h = l - 3, uses word (w / 2^(h+1)) 2^h
+ w mod 2^h and byte pos mod 8. -/
def swSlot (l pos : ℕ) : ℕ × ℕ :=
  let wd := pos / 8
  let by_ := pos % 8
  if l < 3 then (wd / 2, by_ + if wd % 2 = 1 then 2 ^ l else 0)
  else let h := l - 3; ((wd / 2 ^ (h + 1)) * 2 ^ h + wd % 2 ^ h, by_)

variable (L : SibLayout)

/-- Updates entry `i` of a list of AND words: it XORs `a`, `b` and `c` into the entry's three expressions and ORs `m` into
its mask. -/
def twUpd (tw : List AndW) (i : ℕ) (a b c : WordExpr) (m : W) : List AndW :=
  tw.modify i fun x => (x.1 ^^^ a, x.2.1 ^^^ b, x.2.2.1 ^^^ c, x.2.2.2 ||| m)

/-- Bit `b` of accepted byte `t`, which is byte 7 + t of the accepted-byte words, copied to every bit of `mask`. -/
def jbit (t b : ℕ) (mask : W) : WordExpr := sp (L.jbW ((7 + t) / 8)) (8 * ((7 + t) % 8) + b) mask

/-- The index of the shuffle word for level `lev` of bin `bin`, which is entry 8 bin + lev of `eq`. -/
def eqWd (lev bin : ℕ) : ℕ := L.eqW (8 * bin + lev)

/-- The last bit of the run of step `t` in level `lev` of its bin, copied to every bit of `mask`. -/
def top (lev t : ℕ) (mask : W) : WordExpr := sp (eqWd L lev (place t).1) ((place t).2 + t - 1) mask

/-- The expression for the signs of entries 0 to `t` after step `t`, at offset 0. It takes bit `t` of the `sp` word at bit
`t`. For `t` above 0 it adds the run of step `t` in level 7 of its bin, moved to offset 0 and XORed with its rotation
by one bit. -/
def sigma (t : ℕ) : WordExpr :=
  let s := sp L.sp t (1#64 <<< t)
  if t = 0 then s else
    let g := ((wd (eqWd L 7 (place t).1)).mask (low t <<< (place t).2)).rot (-((place t).2 : ℤ))
    g.rot 1 ^^^ g ^^^ s

/-- Appends one AND word for each position plane `b` below 8, on the low 49 bits. The word forces bit `t` of plane `b` to
be bit `b` of 207 + t where `col` is set, and bit `b` of accepted byte `t` elsewhere. -/
def step4Planes (acc : List AndW) : List AndW :=
  (List.range 8).foldl (fun acc b =>
    let ib : W := BitVec.ofNat 64 ((List.range 49).foldl (fun a t => a + ((207 + t) / 2 ^ b % 2) * 2 ^ t) 0)
    let jp := (List.range 49).foldl (fun a t => a ^^^ jbit L t b (1#64 <<< t)) (kc ib)
    push acc (wd L.col ^^^ kc ones) jp (wd (L.sibOut + b) ^^^ kc ib) (low 49)) acc

/-- Appends the eight AND words of bin `bin`, under the mask of its steps' runs, where the difference of a level XORs each
bit of a run with the bit below it in that run. Seven words mark, in the run of each step t, the earlier entries whose
eight position bits equal accepted byte t: levels 0 to 3 test two planes each, levels 4 and 5 AND these in pairs, and
the difference of level 6 is the AND of levels 4 and 5. The last word makes the difference of level 7 equal bit t of
stream lane 0 at a marked entry, and the sign from `sigma` at step t - 1 elsewhere. -/
def binRows (acc : List AndW) (bin : ℕ) : List AndW :=
  let steps := (List.range' 1 48).filter fun t => (place t).1 = bin
  let m : W := steps.foldl (fun a t => a ||| low t <<< (place t).2) 0
  let same := fun b : ℕ => steps.foldl (fun a t =>
    let o := (place t).2
    a ^^^ ((wd (L.sibOut + b)).mask (low t)).rot o ^^^ jbit L t b (low t <<< o)) (kc ones)
  let inner : W := steps.foldl (fun a t => a ||| low (t - 1) <<< (place t).2) 0
  let diff := fun lev : ℕ => wd (eqWd L lev bin) ^^^ ((wd (eqWd L lev bin)).mask inner).rot 1
  let acc := (List.range 4).foldl (fun acc i => push acc (same (2 * i)) (same (2 * i + 1)) (wd (eqWd L i bin)) m) acc
  let acc := push acc (wd (eqWd L 0 bin)) (wd (eqWd L 1 bin)) (wd (eqWd L 4 bin)) m
  let acc := push acc (wd (eqWd L 2 bin)) (wd (eqWd L 3 bin)) (wd (eqWd L 5 bin)) m
  let acc := push acc (wd (eqWd L 4 bin)) (wd (eqWd L 5 bin)) (diff 6) m
  let old := steps.foldl (fun a t => a ^^^ (sigma L (t - 1)).rot (place t).2) (kc 0)
  let s := steps.foldl (fun a t => a ^^^ sp (L.xofW 0) t (low t <<< (place t).2)) (kc 0)
  push acc (diff 6) (old ^^^ s) (old ^^^ diff 7) m

/-- The AND words of the shuffle step: the position planes of `step4Planes`, then the rows of `binRows` for bins 0 to 18. -/
def step4 : List AndW := (List.range 19).foldl (binRows L) (step4Planes L [])

/-- The first linear constraint, zero on its low 49 bits. It says that bit 0 of `col` is zero. It also says that bit t of
`col` equals the last bit of step t's run in level 6, for steps 1 to 48. -/
def linCol : WordExpr := (List.range' 1 48).foldl (fun a t => a ^^^ top L 6 t (1#64 <<< t)) (wd L.col)

/-- The second linear constraint, zero on its low 49 bits. It says that bit 0 of `sp` is bit 0 of stream lane 0, and that
bit t of `sp` is bit t - 1 of `sp` XOR bit t of that lane for t from 1 to 48. So `sp` holds the prefix parities of the
sign bits. -/
def linSp : WordExpr := wd L.sp ^^^ ((wd L.sp).mask (low 48)).rot 1 ^^^ wd (L.xofW 0)

/-- The third linear constraint, zero on its low 49 bits. It says that output plane 8 equals `sigma` at step 48, the final
signs. -/
def linSign : WordExpr := wd (L.sibOut + 8) ^^^ sigma L 48

/-- The 17 lanes of the SampleInBall stream under the word assignment `z`, indexed by natural numbers. Lane `i` for `i <
17` is the value of word `L.xofW i`, and every later index gives 0. -/
def xofLanes (z : ℕ → W) : ℕ → W := fun i => if i < 17 then z (L.xofW i) else 0

/-- The multiset of 49 (position, sign) pairs that the output planes hold. Entry `e` takes its position from bit `e` of
planes 0 to 7, read as a number below 256, and its sign from bit `e` of plane 8. -/
def outPairs (z : ℕ → W) : Multiset (Fin 256 × Bool) :=
  Finset.univ.val.map fun e : Fin 49 =>
    (Fin.ofNat 256 (∑ b : Fin 8, if (z (L.sibOut + b)).getLsbD e then 2 ^ (b : ℕ) else 0),
      (z (L.sibOut + 8)).getLsbD e)

end Aggregate.Circuit.Rounds.Circ
