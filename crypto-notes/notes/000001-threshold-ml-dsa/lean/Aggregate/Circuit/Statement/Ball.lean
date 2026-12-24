import Aggregate.Circuit.Statement.BallBase
import Aggregate.Circuit.Statement.Lanes
import Aggregate.Circuit.Statement.SampleInBall
/-! # SampleInBall rows of the slot circuit with the 264-byte stream

This module defines the layout of word addresses and the AND words of the slot circuit that run SampleInBall when its
stream may take 264 bytes. It belongs to section 2 of specs/aggregate-inner-proof.md and to the 264-byte cut of
section 4 of specs/moraine-two-layer.md. It builds step 1 (acceptance), step 2 (thermometer tables) and step 3 (inverse butterfly),
and it takes step 4 and the three linear constraints from the layout of the shorter stream through a projection. The
statement `SibSound8` concerns a layout whose addresses are all distinct and an assignment that meets all AND words
and the three linear constraints on their low 49 bits. It claims that SampleInBall then ends within the 264 bytes and
that the output words hold its pairs of position and sign. -/

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ

/-- The addresses of the slot words that the SampleInBall rows use with the 264-byte stream. `xof` addresses the sign word
and the 32 stream words, `d` the 32 counter words, `cw` the 32 carry words, `th` the 21 thermometer words and `sw` the
112 switch words of the butterfly. `jb` (7 words), `eq` (152 words), `col`, `sp` and `sibOut` (the first of nine
consecutive output words) address the words that step 4 and the linear constraints read. -/
structure SibLayout8 where
  xof : Fin 33 → ℕ
  d : Fin 32 → ℕ
  cw : Fin 32 → ℕ
  th : Fin 21 → ℕ
  sw : Fin 112 → ℕ
  jb : Fin 7 → ℕ
  eq : Fin 152 → ℕ
  col : ℕ
  sp : ℕ
  sibOut : ℕ

namespace SibLayout8

variable (L : SibLayout8)

/-- The address of lane `i` of the stream, where lane 0 is the sign word. It returns address 0 for `i` of 33 or more. -/
def xofW (i : ℕ) : ℕ := if h : i < 33 then L.xof ⟨i, h⟩ else 0
/-- The address of counter word `i`. It returns address 0 for `i` of 32 or more. -/
def dW (i : ℕ) : ℕ := if h : i < 32 then L.d ⟨i, h⟩ else 0
/-- The address of carry word `i` of step 1. It returns address 0 for `i` of 32 or more. -/
def cwW (i : ℕ) : ℕ := if h : i < 32 then L.cw ⟨i, h⟩ else 0
/-- The address of thermometer word `i`. It returns address 0 for `i` of 21 or more. -/
def thW (i : ℕ) : ℕ := if h : i < 21 then L.th ⟨i, h⟩ else 0
/-- The address of switch word `i` of the butterfly. It returns address 0 for `i` of 112 or more. -/
def swW (i : ℕ) : ℕ := if h : i < 112 then L.sw ⟨i, h⟩ else 0
/-- The address of word `i` of `jb`, an output word of the butterfly's last stage. It returns address 0 for `i` of 7 or
more. -/
def jbW (i : ℕ) : ℕ := if h : i < 7 then L.jb ⟨i, h⟩ else 0

/-- The layout `L` names pairwise distinct words. The list covers the 33 stream words `xof`, the fields `d`, `cw`, `th`,
`sw`, `jb` and `eq`, the words `col` and `sp`, and the nine words from `sibOut` to `sibOut + 8`. -/
def Nodup : Prop :=
  (List.ofFn L.xof ++ List.ofFn L.d ++ List.ofFn L.cw ++ List.ofFn L.th ++ List.ofFn L.sw ++ List.ofFn L.jb ++
    List.ofFn L.eq ++ [L.col, L.sp] ++ (List.range 9).map (L.sibOut + ·)).Nodup

/-- The layout of the shorter stream that shares the sign word, `jb`, `eq`, `col`, `sp` and `sibOut` with `L`. Its other
fields are those of `L` cut to the shorter sizes, and nothing in this module reads them. Step 4 and the linear
constraints are taken at this layout. -/
def proj : SibLayout where
  xof i := L.xof ⟨i.val, by omega⟩
  d i := L.d ⟨i.val, by omega⟩
  cw i := L.cw ⟨i.val, by omega⟩
  th i := L.th ⟨i.val, by omega⟩
  sw i := L.sw ⟨i.val, by omega⟩
  jb := L.jb
  eq := L.eq
  col := L.col
  sp := L.sp
  sibOut := L.sibOut

end SibLayout8

/-- The order of the thermometer tables as pairs (level v, stage s): v runs from 7 down to 2, and for each v the stage s
runs from v to 7. Each table has 2^(7 - s) blocks of 2^v bits, and the list has 21 entries. -/
def thOrder8 : List (ℕ × ℕ) :=
  (List.range 6).flatMap fun i => (List.range' (7 - i) (i + 1)).map fun s => (7 - i, s)

/-- Walks the list of tables from bit offset `at_` and returns the bit address of block `blk` of the table at level `lev`
and stage `l`. Each table that does not match adds its size 2^(7 - s) 2^v to the offset. If no table matches, it
returns the total offset. -/
def thAddrAux8 (l blk lev : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], at_ => at_
  | (v, s) :: rest, at_ => if v = lev ∧ s = l then at_ + blk * 2 ^ v else thAddrAux8 l blk lev rest (at_ + 2 ^ (7 - s) * 2 ^ v)

/-- The bit address, within the thermometer words, of block `blk` of the table at stage `l` and level `lev`. An unknown
table gives the total size, 1284 bits. -/
def thAddr8 (l blk lev : ℕ) : ℕ := thAddrAux8 l blk lev thOrder8 0

variable (L : SibLayout8)

/-- Counter word `v` with bit 7 of each byte cleared. For the last word (`v` = 31), the top byte is the constant 127
instead. -/
def dn (v : ℕ) : WordExpr :=
  if v < 31 then (wd (L.dW v)).mask (0x7f#64 * B0)
  else (wd (L.dW v)).mask ((0x7f#64 * B0) >>> 8) ^^^ kc (0x7f#64 <<< 56)

/-- The term that equals `mask` when bit min(`b`, 6) of counter byte `m` - 1 is set, and 0 otherwise. It is the counter
bit that goes with stream byte `m`, for `m` of 1 or more. -/
def dbit (m b : ℕ) (mask : W) : WordExpr := sp (L.dW ((m - 1) / 8)) (8 * ((m - 1) % 8) + min b 6) mask

/-- Appends to `acc` the two AND words of the acceptance step for stream word `v`. The first adds to each stream byte the
low six bits of the byte of `dn` one place before it (48 before the first byte of the stream) and puts the carries in
carry word `v`. The second makes each byte of `dn L v` that earlier byte of `dn` less one modulo 128 if bit 7 of the
carry byte and bit 6 of the earlier byte are both clear, and equal to it otherwise. -/
def step1Word (acc : List AndW) (v : ℕ) : List AndW :=
  let dp := ((dn L v).mask (ones >>> 8)).rot 8 ^^^ (if v = 0 then kc 48 else ((dn L (v - 1)).mask (0xff#64 <<< 56)).rot 8)
  let cin := ((wd (L.cwW v)).mask (0x7f#64 * B0)).rot 1
  let acc := push acc (wd (L.xofW (1 + v)) ^^^ cin) (dp.mask (0x3f#64 * B0) ^^^ cin) (wd (L.cwW v) ^^^ cin) ones
  let bw := dp ^^^ dn L v
  push acc (bw.mask (0x3f#64 * B0) ^^^ ((wd (L.cwW v)).mask (0x80#64 * B0)).rot (-1) ^^^ kc (0x40#64 * B0))
    (dp ^^^ kc ones) ((bw.mask (0x7e#64 * B0)).rot (-1) ^^^ (bw.mask B0).rot 6) (0x7f#64 * B0)

/-- The AND words of step 1, acceptance, for the 32 stream words in order. -/
def step1 : List AndW := (List.range 32).foldl (step1Word L) []

/-- Adds the two halves of block `blk` of the table at stage `l` and level `lev` to the rows of `tw` for the thermometer
words that hold them. The lower half is bit `lev` - 1 of the counter before stream byte `blk` 2^(`l` + 1) + 2^`l` AND
the previous level, and the upper half is their OR. The previous level is the two bits (bit 0 of that counter, 1) at
level 2, and otherwise the same block one level down. -/
def thTable (tw : List AndW) (l blk lev : ℕ) : List AndW :=
  let m := blk * 2 ^ (l + 1) + 2 ^ l
  let h := 2 ^ (lev - 1)
  let prev := if lev = 2 then dbit L m 0 1 ^^^ kc 2 else
    let p := thAddr8 l blk (lev - 1)
    ((wd (L.thW (p / 64))).mask (low h <<< (p % 64))).rot (-((p % 64 : ℕ) : ℤ))
  (List.range 2).foldl (fun tw up =>
    let at_ := thAddr8 l blk lev + up * h
    let i := at_ / 64
    let o := at_ % 64
    let mk := low h <<< o
    let nt := kc (if up = 1 then mk else 0)
    twUpd tw i (dbit L m (lev - 1) mk ^^^ nt) (prev.rot o ^^^ nt) ((wd (L.thW i)).mask mk ^^^ nt) mk) tw

/-- The triples (`l`, `blk`, `lev`) of step 2 in loop order. The stage `l` runs from 2 to 7, `blk` below 2^(7 - `l`), and
`lev` from 2 to `l`. -/
def thLoop : List (ℕ × ℕ × ℕ) :=
  (List.range' 2 6).flatMap fun l => (List.range (2 ^ (7 - l))).flatMap fun blk =>
    (List.range' 2 (l - 1)).map fun lev => (l, blk, lev)

/-- The AND words of step 2, the thermometer tables. It starts from 21 empty rows, adds each table of `thLoop` in order,
and then emits one AND word for each of the 21 table words. -/
def step2 : List AndW :=
  let tw := thLoop.foldl (fun tw x => thTable L tw x.1 x.2.1 x.2.2) (List.replicate 21 (kc 0, kc 0, kc 0, 0))
  tw.foldl (fun acc x => push acc x.1 x.2.1 x.2.2.1 x.2.2.2) []

/-- The control of switch `s` at butterfly stage `l`, with the row that receives it and its byte mask. Take bit min(`l`,
6) of the counter before stream byte (`s` div 2^`l`) 2^(`l` + 1) + 2^`l`: the control is this bit at stage 0, and at
stage 1 when `s` is odd. Otherwise it is the complement of this bit XOR a second bit, which is counter bit 0 at stage
1 and bit `s` mod 2^`l` of the block's table at level `l` at later stages. -/
def ctlTerm (l s : ℕ) : WordExpr × ℕ × W :=
  let p := lowerPos l s
  let vb := swSlot l p
  let mask := 0xff#64 <<< (8 * vb.2)
  let blk := s / 2 ^ l
  let o := s % 2 ^ l
  let m := blk * 2 ^ (l + 1) + 2 ^ l
  (dbit L m l mask ^^^ kc mask ^^^
      (if l = 0 then kc mask else if l = 1 then (if o = 0 then dbit L m 0 mask else kc mask)
       else let a := thAddr8 l blk l + o; sp (L.thW (a / 64)) (a % 64) mask), vb.1, mask)

/-- The 16 rows (control, mask) of butterfly stage `l`. Each of the stage's 128 switches adds its control to the row that
`ctlTerm` names and its mask to that row's mask. At the last stage it skips each switch whose upper position p + 128
lies below 207. -/
def ctlRows (l : ℕ) : List (WordExpr × W) :=
  (List.range 128).foldl (fun rows s =>
    let p := lowerPos l s
    if l = 7 ∧ p + 2 ^ l < 207 then rows else
    let c := ctlTerm L l s
    rows.modify c.2.1 fun r => (r.1 ^^^ c.1, r.2 ||| c.2.2)) (List.replicate 16 (kc 0, 0))

/-- One stage `l` of the inverse butterfly on the stream expressions `x`. Below stage 7 it appends 16 AND words (control
AND difference equals switch word) and applies the switch words to `x`, which swaps bytes within a word below stage 3
and bytes at equal places of two words at stages 3 to 6. Stage 7 leaves `x` unchanged and appends 7 AND words, for
rows 9 to 15, each stating under the row's mask that control AND difference equals a `jb` word XOR the upper stream
expression. -/
def stage (acc : List AndW) (x : List WordExpr) (l : ℕ) : List AndW × List WordExpr :=
  let rows := ctlRows L l
  if l < 3 then
    let lm : W := (List.range 8).foldl (fun a b => if (b / 2 ^ l) % 2 = 0 then a ||| 0xff#64 <<< (8 * b) else a) 0
    let r : ℤ := 8 * 2 ^ l
    (List.range 16).foldl (fun (st : List AndW × List WordExpr) v =>
      let df := fun e : WordExpr => (e ^^^ e.rot (-r)).mask lm
      let x := st.2
      let b := df (x.getD (2 * v) default) ^^^ (df (x.getD (2 * v + 1) default)).rot r
      let t := wd (L.swW (16 * l + v))
      (push st.1 (rows.getD v (kc 0, 0)).1 b t ones,
        (x.modify (2 * v) fun e => e ^^^ t.mask lm ^^^ (t.mask lm).rot r).modify (2 * v + 1)
          fun e => e ^^^ t.mask (~~~lm) ^^^ (t.mask (~~~lm)).rot (-r))) (acc, x)
  else
    let h := 2 ^ l / 8
    (List.range 16).foldl (fun (st : List AndW × List WordExpr) v =>
      let x := st.2
      let lo := lowerPos (l - 3) v
      let df := x.getD lo default ^^^ x.getD (lo + h) default
      if l < 7 then
        let t := wd (L.swW (16 * l + v))
        (push st.1 (rows.getD v (kc 0, 0)).1 df t ones,
          (x.modify lo fun e => e ^^^ t).modify (lo + h) fun e => e ^^^ t)
      else if 16 ≤ v + 7 then
        (push st.1 (rows.getD v (kc 0, 0)).1 df (wd (L.jbW (v + 7 - 16)) ^^^ x.getD (lo + h) default)
          (rows.getD v (kc 0, 0)).2, x)
      else st) (acc, x)

/-- The AND words of step 3, the inverse butterfly. It runs stages 0 to 7 on stream lanes 1 to 32 and keeps the AND words. -/
def step3 : List AndW :=
  ((List.range 8).foldl (fun (st : List AndW × List WordExpr) l => stage L st.1 st.2 l)
    ([], (List.range 32).map fun i => wd (L.xofW (i + 1)))).1

/-- The AND words of steps 1 to 4 in order. Step 4 is that of the shorter layout, taken at the projection `L.proj`. -/
def sibAnds8 : List AndW := step1 L ++ step2 L ++ step3 L ++ Circ.step4 L.proj

/-- The 33 lanes of the 264-byte SampleInBall stream, read from the witness `z` at the words `xof` of the layout. Index
`i` below 33 gives the value of `z` at word `L.xofW i`, and any larger index gives 0. -/
def xofLanes8 (z : ℕ → W) : ℕ → W := fun i => if i < 33 then z (L.xofW i) else 0

/-- The SampleInBall rows with the 264-byte stream are sound. Take any layout `L` whose words are distinct and any witness
`z`. Suppose every AND word of `sibAnds8 L` holds at `z`, and the linear constraints `linCol`, `linSp` and `linSign`
of the projected layout vanish on their low 49 bits. Then SampleInBall on the 264 bytes of `xofLanes8 L z` ends within
those bytes and returns a challenge `c`. The output words `outPairs` hold the 49 pairs (position, sign) of `c`. -/
def SibSound8 : Prop :=
  ∀ (L : SibLayout8), L.Nodup → ∀ z : ℕ → W, (∀ x ∈ sibAnds8 L, x.Ok z) →
    (linCol L.proj).eval z &&& low 49 = 0 → (linSp L.proj).eval z &&& low 49 = 0 →
    (linSign L.proj).eval z &&& low 49 = 0 →
    ∃ c, Ball.sampleInBall (lanesBytes (xofLanes8 L z) 33) = some c ∧ outPairs L.proj z = pairsOf c

end Aggregate.Circuit.Rounds.Circ.Ball8
