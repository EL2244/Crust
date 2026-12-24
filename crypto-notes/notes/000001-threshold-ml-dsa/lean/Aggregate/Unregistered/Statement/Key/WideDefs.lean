import Aggregate.Circuit.Proof.Shake.Lane
import Aggregate.Unregistered.Statement.Key.BlockDefs
import Aggregate.Unregistered.Statement.Key.SigDefs
/-! # The slot for unregistered keys, its addresses and an entry's record

This module lays out the slot of 2^17 words of section 4 of specs/unregistered-keys.md. Blocks 0 to 29,
of 128 steps each, run the block circuit, and blocks 30 and 31 run the signature circuit. The module defines the
addresses in lanes 30 and 31, the set Pub with its values P[a], and the set Dst with its sources. It also defines the
record of 252 words of section 3, built from a key and the message representative mu. -/

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ

/-- The index in the slot of word `j` of the block circuit when it runs in block `b`. For `j` = 128 lane + t with t < 128,
it is 4096 lane + 128 `b` + t. -/
def blockWord (b j : ℕ) : ℕ := j / 128 * 4096 + 128 * b + j % 128
/-- The index in the slot of word `j` of the signature circuit, which runs in blocks 30 and 31. For `j` = 256 lane + t
with t < 256, it is 4096 lane + 3840 + t. -/
def sigWord (j : ℕ) : ℕ := j / 256 * 4096 + 3840 + j % 256
/-- The index in the slot of the word at address `a`, namely 30 * 4096 + `a`. Addresses below 4096 name words of lane 30,
and addresses from 4096 to 8191 name words of lane 31. -/
def wordAt (a : ℕ) : ℕ := 30 * 4096 + a

/-- The list `rows` extended to length `n` with copies of the default generic row, which states 0 AND 0 = 0. A list of `n`
or more rows stays unchanged. -/
def filled (n : ℕ) (rows : List GenRow) : List GenRow := rows ++ List.replicate (n - rows.length) default

/-- The circuit of a whole slot, whose lanes have 2^12 words. Its calls of the permutation are the `units` of `blockCirc`
for each block b < 30, with steps shifted by 128 b and words renamed by `blockWord`, then the `units` of `sigCirc`,
with steps shifted by 3840 and words renamed by `sigWord`. Its generic rows come in the same order and with the same
renaming of words, and `filled` extends them to 2,048 rows for each block and to 4,096 rows for the signature circuit. -/
def fullCirc : CCirc :=
  ⟨12, (List.range 30).flatMap (fun b => blockCirc.units.map (renU (128 * b + ·) (blockWord b))) ++
      sigCirc.units.map (renU (3840 + ·) sigWord),
    (List.range 30).flatMap (fun b => filled 2048 (blockCirc.genRows.map (renG (blockWord b)))) ++
      filled 4096 (sigCirc.genRows.map (renG sigWord))⟩

/-- The pair (r, c) such that block `b` < 30 computes entry (r, c) of ML-DSA's matrix A in the NTT domain. For `b` = k + 8
y with k < 8, the pair is (k, y) if k < 6, and (k - 6 + 2 y, 4) otherwise. -/
def poly (b : ℕ) : ℕ × ℕ := if b % 8 < 6 then (b % 8, b / 8) else (b % 8 - 6 + 2 * (b / 8), 4)
/-- The word D_b = c + 256 r, where (r, c) is `poly b`. The block circuit of block `b` takes it as an input beside rho. -/
def indexWord (b : ℕ) : W := BitVec.ofNat 64 ((poly b).2 + 256 * (poly b).1)

/-- The address of the word at lane 31, block `k` + 8 `y`, step `t`. -/
def lane31 (k y t : ℕ) : ℕ := 4096 + 128 * (k + 8 * y) + t
/-- The address of the word that holds bit `e` of the coefficients 64 `y` to 64 `y` + 63 of t1[`k`]. It lies in lane 31 of
block `k` + 8 `y`, at step 92 + `e` if `e` < 4 and at step 115 + `e` otherwise. -/
def t1At (k y e : ℕ) : ℕ := lane31 k y (if e < 4 then 92 + e else 115 + e)
/-- The address of word `i` of mu: lane 31, block 31, step 112 + `i`. -/
def muAt (i : ℕ) : ℕ := lane31 7 3 (112 + i)

/-- The set Dst as 552 pairs of an address and the address of its source, one for each k < 6, y < 4 and e < 23. The copy
lies in lane 31 of block k + 8 y at step 96 + e, and its source lies in lane 31 of block 6 + (k mod 2) + 8 floor(k /
2) at step y + 4 e. The source is the output word with bit e of the coefficients 64 y to 64 y + 63 of entry (k, 4) of
ML-DSA's matrix A in the NTT domain. -/
def copies : List (ℕ × ℕ) :=
  (List.range 6).flatMap fun k => (List.range 4).flatMap fun y => (List.range 23).map fun e =>
    (lane31 k y (96 + e), lane31 (6 + k % 2) (k / 2) (y + 4 * e))

/-- The 560 addresses of the set Pub. They are steps 120 to 127 of lane 30 in each block below 30, then steps 92 to 95 and
119 to 127 of lane 31 in each block k + 8 y with k < 6 and y < 4, then the eight addresses of mu. -/
def pubAt : List ℕ :=
  (List.range 30).flatMap (fun b => (List.range 8).map fun t => 128 * b + 120 + t) ++
  (List.range 24).flatMap (fun x => (List.range' 92 4 ++ List.range' 119 9).map (lane31 (x % 6) (x / 6))) ++
  (List.range 8).map muAt

/-- The addresses that hold word `x` < 252 of a record. A word `x` < 4 of rho stands in lane 30 at step 120 + `x` of each
of the blocks 0 to 29. Word 4 + 40 k + 10 y + e of the key, with k < 6, y < 4 and e < 10, stands at `t1At k y e`
alone, and word 244 + i stands at `muAt i` alone. -/
def holders (x : ℕ) : List ℕ :=
  if x < 4 then (List.range 30).map fun b => 128 * b + 120 + x
  else if x < 244 then [t1At ((x - 4) / 40) ((x - 4) % 40 / 10) ((x - 4) % 10)]
  else [muAt (x - 244)]

/-- The pairs (a, P[a]) whose word may differ from zero, for a record given as the function `row` on 0 to 251. Each word
of the record is paired with each address in `holders`. The word `indexWord b` is paired with step 124 of lane 30 in
each block b < 30. -/
def spreadRow (row : ℕ → W) : List (ℕ × W) :=
  (List.range 252).flatMap (fun x => (holders x).map fun a => (a, row x)) ++
    (List.range 30).map fun b => (128 * b + 124, indexWord b)

/-- The value P[a] for the record `row`. It is the word of the first pair of `spreadRow row` with address `a`, and zero if
no pair has that address. -/
def pubWord (row : ℕ → W) (a : ℕ) : W := (((spreadRow row).find? fun p => p.1 = a).map (·.2)).getD 0

/-- Word `x` < 244 of the key `pk`, where words 0 to 3 are the first four little-endian words of `pk`, which hold rho. For
`x` = 4 + 10 g + e with e < 10, bit u of the word is bit 256 + 10 (64 g + u) + e of the key's bit string, or zero past
its end. With g = 4 k + y and y < 4, this is bit e of coefficient 64 y + u of t1[k]. -/
def keyWord (pk : List Octet) (x : ℕ) : W :=
  if x < 4 then Shake.laneOf pk x
  else BitVec.ofFnLE fun u : Fin 64 =>
    (bytesToBits pk).getD (256 + 10 * (64 * ((x - 4) / 10) + u.val) + (x - 4) % 10) false

/-- Word `x` of the record of the key `pk` and the message representative `mu`. Words below 244 are the key's words, and
word 244 + i is little-endian word i of `mu`. -/
def rowOf (pk mu : List Octet) (x : ℕ) : W := if x < 244 then keyWord pk x else Shake.laneOf mu (x - 244)

end Aggregate.Circuit.Unregistered
