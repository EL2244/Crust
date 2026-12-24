import Aggregate.Honest.Statement.TableValue
/-! # The words of a message, and the weights of their bits

This file imports no library, so that tests can be compiled. -/

namespace Aggregate.Honest.Value

open Aggregate.Iop.Fidelity.Tie

/-- The number that a list of bytes encodes in little-endian order. The first byte has weight 1, and the empty list gives
0. -/
def leNat : List (Fin 256) → Nat
  | [] => 0
  | b :: l => b.val + 256 * leNat l

/-- Cuts a list of bytes into runs of eight and reads each run as a little-endian 64-bit word. A shorter last run reads as
if filled with zero bytes. The first argument bounds the count of words, and bytes past that count are dropped. -/
def chunks : Nat → List (Fin 256) → List (BitVec 64)
  | 0, _ => []
  | _, [] => []
  | n + 1, b :: l => BitVec.ofNat 64 (leNat ((b :: l).take 8)) :: chunks n ((b :: l).drop 8)

/-- The message `m`, then the byte 0x1F, then zero bytes, with 0x80 XORed into the last byte. The length `n` is the least
one above the length of `m` that makes 64 + n a multiple of 136. So it is 72 for messages of at most 71 bytes, and 208
for messages of 72 to 207 bytes. -/
def padded (m : List (Fin 256)) : List (Fin 256) :=
  let n := (64 + m.length + 1 + 135) / 136 * 136 - 64
  (List.range n).map fun p => Fin.ofNat 256
    ((if p < m.length then (m.getD p 0).val else if p = m.length then 0x1f else 0) ^^^ (if p + 1 = n then 0x80 else 0))

/-- The 27 words words(M') of section 4 of specs/moraine-two-layer.md. Words 0 to 25 are the little-endian words of
`padded m`, filled with zero words or cut to 26. Word 26 is all ones if `m` has more than 71 bytes, and zero
otherwise. -/
def wordsOf (m : List (Fin 256)) : List (BitVec 64) :=
  let w := chunks (padded m).length (padded m)
  (w ++ List.replicate (26 - w.length) 0).take 26 ++ [if 71 < m.length then BitVec.allOnes 64 else 0]

def rowOf (ws : Array (List (BitVec 64))) (j : Nat) : List (BitVec 64) :=
  if j < 16 + ws.size then ws.getD (if j < 16 then 0 else j - 16) (wordsOf []) else []

variable {C : Type} [Add C] [Mul C] [Zero C] [One C]

/-- Entry 64 i + b, for i < 27 and b < 64, is the weight at the point `P` of bit b of word i of a row of a message table.
It is eq of the two coordinates from `MU` + `M` at b div 16, times eq of the 11 coordinates from `MU` at (b mod 16) +
16 cr + 32 idx, times the product of 1 + `P` (`MU` + j) over 11 <= j < `M`. Here (cr, idx) is (1, 8 + i) for i < 9,
(1, 23 + i) for 9 <= i < 26 and (0, 2) for i = 26, as in section 8 of specs/aggregate-proof-system.md, where `M` is
MR. -/
def bitWeights (MU M : Nat) (P : Nat → C) : Array C :=
  let sel := eqTable (from' (MU + M) P) 2
  let row := eqTable (from' MU P) 11
  let high := (List.range (M - 11)).foldr (fun k z => z * (1 + P (MU + 11 + k))) 1
  ((List.range (27 * 64)).map fun n =>
    let i := n / 64
    let b := n % 64
    let x := b % 16 + 16 * (if i < 26 then 1 else 0) + 32 * (if i < 9 then 8 + i else if i < 26 then 23 + i else 2)
    sel.getD (b / 16) 0 * (row.getD x 0 * high)).toArray

end Aggregate.Honest.Value
