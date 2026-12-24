import Aggregate.Circuit.Statement.Gates
/-! # The block circuit

This module defines the block circuit of section 4 of specs/unregistered-keys.md, which computes one
polynomial of ExpandA by RejNTTPoly under the cut at 280 draws. Five calls of the permutation give the stream. AND
words test each draw against q, count the rejections in five bit planes, and close the gaps in five stages that shift
by 1, 2, 4, 8 and 16 places. A constraint on bits is written over named variables, `loc` assigns each variable a bit
of one of the block's words, and an AND word holds one constraint for each of its 64 bits. -/

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ

/-- The number 128 `l` + `t` of the block's word at lane `l` and step `t`. -/
def word (l t : ℕ) : ℕ := l * 128 + t

/-- The named bits of the block circuit. `p1 a k` to `p4 a k` are product `k` of the four levels that test draw `a`
against q, `cnt j a` is bit `j` of the count of rejections among draws 0 to `a`, `high` is the product of bits 4 and 3
of the last count, and `tk b i` says that place `i` takes a draw in stage `b`. `val b i e` is bit `e` of the value at
place `i` before stage `b`, so `val 0` names the draws and `val 5` names the output. -/
inductive Var
  | p1 (a k : ℕ) | p2 (a k : ℕ) | p3 (a k : ℕ) | p4 (a k : ℕ)
  | cnt (j a : ℕ) | high | tk (b i : ℕ) | val (b i e : ℕ)
  deriving DecidableEq

/-- The number of working word `i` of the block. The first 372 run from lane 28, step 0, to lane 30, step 115. The later
ones are steps 120 to 127 of lanes 0, 1, 2 and so on. -/
def fw (i : ℕ) : ℕ := if i < 372 then word 28 0 + i else word ((i - 372) / 8) (120 + (i - 372) % 8)

/-- The block's word that holds word `i` of the SHAKE128 stream. It is lane `i` mod 21 after the last round of call `i`
div 21 of the permutation, at step 24 (`i` div 21) + 23. -/
def streamWord (i : ℕ) : ℕ := word (i % 21) (24 * (i / 21) + 23)

/-- The number of places that hold a value before stage `b`: 280 for `b` up to 3, 272 for `b` = 4, and 256 from 5 on.
Stage `b` reads `places b` places and writes `places (b + 1)`. -/
def places (b : ℕ) : ℕ := if b ≤ 3 then 280 else if b = 4 then 272 else 256

/-- The index, as an argument of `fw`, of the first word that holds the bits `tk b i` of stage `b`. It is 123, 245, 358,
363 or 368 for `b` from 0 to 4, and 0 for larger `b`. -/
def moves (b : ℕ) : ℕ := [123, 245, 358, 363, 368].getD b 0

/-- The word of the block that holds a variable, and the variable's bit in that word. Bit `e` of draw `i` is bit 24 `i` +
`e` of the stream, and bit `e` of output `i` is bit `i` mod 64 of the word at lane 31, step `i` div 64 + 4 `e`. All
other variables lie in words given by `fw`. -/
def loc : Var → ℕ × ℕ
  | .p1 a k => (fw (468 + a / 8), 8 * (a % 8) + k)
  | .p2 a k => (fw (503 + a / 8), 8 * (a % 8) + k)
  | .p3 a k => (fw (105 + a / 16), 8 * (a % 8) + 2 * k + a / 8 % 2)
  | .p4 a k => (fw (236 + a / 32), 8 * (a % 8) + 4 * k + a / 8 % 4)
  | .cnt j a => (fw (538 + 5 * j + a / 64), a % 64)
  | .high => (fw 357, 0)
  | .tk b i => (fw (moves b + i / 64), if b < 2 ∨ b = 4 then i % 64 else i / 8 % 8 + 8 * (i % 8))
  | .val 0 i e => (streamWord ((24 * i + e) / 64), (24 * i + e) % 64)
  | .val 1 i e => (fw (3 * (i / 8) + e / 8), 8 * (i % 8) + e % 8)
  | .val 2 i e => (fw (128 + 6 * (i / 16) + 2 * (e / 8) + e % 2), 8 * (i % 8) + 2 * (e % 8 / 2) + i / 8 % 2)
  | .val 3 i e =>
    if 256 ≤ i then (fw (348 + 3 * (i / 8 - 32) + e / 8), 8 * (i % 8) + e % 8)
    else (fw (372 + 8 * (4 * (e / 8) + e % 4) + i / 32), 8 * (i % 8) + 4 * (e % 8 / 4) + i / 8 % 4)
  | .val 4 i e =>
    if 256 ≤ i then (fw (250 + e / 4), 16 * (e % 4) + i % 16) else (fw (256 + i / 64 + 4 * e), i % 64)
  | .val _ i e => (word 31 (i / 64 + 4 * e), i % 64)

/-- A sum over GF(2) of bits. `vs` lists the variables, and `k` is the constant term. -/
structure Lin where
  vs : List Var
  k : Bool

/-- The constraint `a` AND `b` = `c` on bits. Each of the fields `a`, `b` and `c` is a sum of variables and a constant. -/
structure Con where
  a : Lin
  b : Lin
  c : Lin

/-- The sum that consists of the variable `x` alone. -/
def pos (x : Var) : Lin := ⟨[x], false⟩
/-- The complement `x` + 1 of the variable `x`. -/
def neg (x : Var) : Lin := ⟨[x], true⟩
/-- The empty sum, whose value is 0. -/
def nil : Lin := ⟨[], false⟩
/-- The constraint `c` if `p` holds, and otherwise the trivial constraint 0 AND 0 = 0. -/
def only (p : Prop) [Decidable p] (c : Con) : Con := if p then c else ⟨nil, nil, nil⟩

/-- The first level of products for draw `a`. For `k` < 5, `p1 a k` is 1 exactly if bits `k` and 8 + `k` of the draw are
both zero. For larger `k`, it is 1 exactly if bits 8 + `k` and 15 + `k` are both one. -/
def c1 (a k : ℕ) : Con :=
  if k < 5 then ⟨neg (.val 0 a k), neg (.val 0 a (8 + k)), pos (.p1 a k)⟩
  else ⟨pos (.val 0 a (8 + k)), pos (.val 0 a (15 + k)), pos (.p1 a k)⟩
/-- The second level of products for draw `a`. For `k` < 3, `p2 a k` is `p1 a k` AND the complement of bit 5 + `k` of the
draw, and `p2 a 3` is `p1 a 3` AND `p1 a 4`. For `k` > 3, `p2 a k` is `p1 a (min (k + 1) 7)` AND bit 12 + `k`. -/
def c2 (a k : ℕ) : Con :=
  if k < 3 then ⟨pos (.p1 a k), neg (.val 0 a (5 + k)), pos (.p2 a k)⟩
  else if k = 3 then ⟨pos (.p1 a 3), pos (.p1 a 4), pos (.p2 a k)⟩
  else ⟨pos (.p1 a (min (k + 1) 7)), pos (.val 0 a (12 + k)), pos (.p2 a k)⟩
/-- The third level of products for draw `a`: `p3 a k` is `p2 a (2 * k)` AND `p2 a (2 * k + 1)`. -/
def c3 (a k : ℕ) : Con := ⟨pos (.p2 a (2 * k)), pos (.p2 a (2 * k + 1)), pos (.p3 a k)⟩
/-- The fourth level of products for draw `a`: `p4 a k` is `p3 a (2 * k)` AND `p3 a (2 * k + 1)`. With the levels below,
`p4 a 0` says that bits 0 to 12 of the draw are zero, and `p4 a 1` says that bits 13 to 22 are one. -/
def c4 (a k : ℕ) : Con := ⟨pos (.p3 a (2 * k)), pos (.p3 a (2 * k + 1)), pos (.p4 a k)⟩

/-- The list that holds bit `j` of the count at draw `a` - 1. It is empty at `a` = 0, where the count starts from zero. -/
def before (j a : ℕ) : List Var := if 0 < a then [.cnt j (a - 1)] else []

/-- The step of the count of rejections at draw `a` on bit `j`. The carry into bit 0 is `p4 a 1` AND NOT `p4 a 0`, which
says that the draw is at least q, and the carry into bit `j` > 0 is 1 exactly if bit `j` - 1 goes from 1 to 0 at this
draw. For `j` < 5 the carry equals the change of bit `j` from the draw before, and for larger `j` it must be zero. -/
def cCnt (j a : ℕ) : Con :=
  ⟨if j = 0 then pos (.p4 a 1) else ⟨before (j - 1) a, false⟩,
   if j = 0 then neg (.p4 a 0) else neg (.cnt (j - 1) a),
   if j < 5 then ⟨.cnt j a :: before j a, false⟩ else nil⟩

/-- The constraint that `high` is bit 4 AND bit 3 of the count at the last draw, 279. -/
def cHigh : Con := ⟨pos (.cnt 4 279), pos (.cnt 3 279), pos .high⟩
/-- The constraint that `high` AND bit `j` of the count at draw 279 is zero. With `cHigh`, the cases `j` < 3 say that this
five-bit count is at most 24. -/
def cLow (j : ℕ) : Con := ⟨pos .high, pos (.cnt j 279), nil⟩

/-- The constraint that `tk b i` is 1 exactly if place `p` = `i` + 2^`b` holds a kept draw before stage `b` and `cnt b p`
is set. For `b` > 0 the first factor is 1 + `cnt 0 p` + `cnt 0 (p - 1)`, plus for each earlier stage `s` the move `tk
s (p - 2 ^ s)` out of `p` and, if `p` + 2^`s` < `places s`, the move `tk s p` into it. For `b` = 0 the first factor is
`cnt 0 (p - 1)` alone. -/
def cTk (b i : ℕ) : Con :=
  let p := i + 2 ^ b
  ⟨⟨(if 0 < b then [.cnt 0 p] else []) ++ [.cnt 0 (p - 1)] ++
      (List.range b).flatMap fun s => (if p + 2 ^ s < places s then [.tk s p] else []) ++ [.tk s (p - 2 ^ s)],
    decide (0 < b)⟩, pos (.cnt b p), pos (.tk b i)⟩

/-- The constraint that fixes bit `e` of place `i` after stage `b`. If `i` + 2^`b` < `places b`, the bit comes from place
`i` + 2^`b` when `tk b i` is set and stays otherwise. For larger `i` the bit stays. -/
def cVal (b i e : ℕ) : Con :=
  if i + 2 ^ b < places b then
    ⟨pos (.tk b i), ⟨[.val b i e, .val b (i + 2 ^ b) e], false⟩, ⟨[.val b i e, .val (b + 1) i e], false⟩⟩
  else ⟨nil, nil, ⟨[.val b i e, .val (b + 1) i e], false⟩⟩

/-- The word expression whose bit `p` is the sum `f p`, for `p` < 64. Each variable of `f p` gives one term, which puts
the bit that `loc` names on bit `p`. Bit `p` of the constant word is the constant of `f p`. -/
def linWord (f : ℕ → Lin) : WordExpr :=
  ⟨(List.range 64).flatMap fun p => (f p).vs.map fun x => .spread (loc x).1 (loc x).2 (1#64 <<< p),
   BitVec.ofFnLE fun p : Fin 64 => (f p.val).k⟩

/-- The AND word that holds the constraint `f p` at bit `p`. Its first three components are the word expressions of the
sides `a`, `b` and `c`, and its fourth is `Circ.ones`. -/
def andWord (f : ℕ → Con) : AndW := (linWord fun p => (f p).a, linWord fun p => (f p).b, linWord fun p => (f p).c, Circ.ones)

/-- A list of `n` AND words. `f i p` is the constraint at bit `p` of word `i`. -/
def group (n : ℕ) (f : ℕ → ℕ → Con) : List AndW := (List.range n).map fun i => andWord (f i)

/-- For a stage, the number `n` of one of its AND words and a bit `p` of that word, the pair of the place and the bit of
its value that are constrained there. Stages 0 to 3 follow the layout that `loc` gives to the values that the stage
reads. Later stages follow the layout of the output. -/
def cell : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, p => ((64 * n + p) / 24, (64 * n + p) % 24)
  | 1, n, p => (8 * (n / 3) + p / 8, 8 * (n % 3) + p % 8)
  | 2, n, p => (16 * (n / 6) + 8 * (p % 2) + p / 8, 8 * (n % 6 / 2) + 2 * (p % 8 / 2) + n % 2)
  | 3, n, p =>
    if 96 ≤ n then (256 + 8 * ((n - 96) / 3) + p / 8, 8 * ((n - 96) % 3) + p % 8)
    else (32 * (n % 8) + 8 * (p % 4) + p / 8, 8 * (n / 32) + 4 * (p % 8 / 4) + n / 8 % 4)
  | _, n, p => (64 * (n % 4) + p, n / 4)

/-- The number of places that can take a draw in stage `b`: the least of `places (b + 1)` and `places b` - 2^`b`. It is
279, 278, 276, 272 and 256 for `b` from 0 to 4. -/
def takers (b : ℕ) : ℕ := min (places (b + 1)) (places b - 2 ^ b)

/-- The 665 AND words of the block circuit, in order. They hold the four levels of products (35, 35, 18 and 9 words), the
carries `cCnt j` for `j` from 0 to 5 (5 words each), one word with `cHigh` at bit 0, one word with `cLow p` at each
bit `p` < 3, the moves `cTk` of the five stages (24 words), and the values `cVal` of the five stages (105, 105, 108,
102 and 92 words). The other bits of the words of `cHigh` and `cLow`, and all bits outside the range of draws, places
or the 23 bits of a value, hold the trivial constraint. -/
def blockAnds : List AndW :=
  group 35 (fun n p => c1 (8 * n + p / 8) (p % 8)) ++
  group 35 (fun n p => c2 (8 * n + p / 8) (p % 8)) ++
  group 18 (fun n p => let a := 16 * n + 8 * (p % 2) + p / 8; only (a < 280) (c3 a (p % 8 / 2))) ++
  group 9 (fun n p => let a := 32 * n + 8 * (p % 4) + p / 8; only (a < 280) (c4 a (p % 8 / 4))) ++
  (List.range 6).flatMap (fun j => group 5 fun n p => only (64 * n + p < 280) (cCnt j (64 * n + p))) ++
  group 1 (fun _ p => only (p = 0) cHigh) ++
  group 1 (fun _ p => only (p < 3) (cLow p)) ++
  (List.range 5).flatMap (fun b => group ((takers b + 63) / 64) fun n p => only (64 * n + p < takers b) (cTk b (64 * n + p))) ++
  (List.range 5).flatMap fun b => group ([105, 105, 108, 102, 92].getD b 0) fun n p =>
    only ((cell b n p).1 < places (b + 1) ∧ (cell b n p).2 < 23) (cVal b (cell b n p).1 (cell b n p).2)

/-- Call `u` of the permutation, which starts at step 24 `u` and uses the round constants `Zerocheck.RC`. Call 0 takes rho
(lane 30, steps 120 to 123) in input lanes 0 to 3, the word D (lane 30, step 124) XOR 0x1f shifted left by 16 bits in
lane 4, 0x80 shifted left by 56 bits in lane 20, and zero elsewhere, which is the padding of SHAKE128. Each later call
takes the state at step 24 `u` - 1, the output of the call before. -/
def blockUnit (u : ℕ) : Call :=
  ⟨24 * u, Zerocheck.RC, fun l =>
    if u = 0 then
      if l.val < 4 then wd (word 30 (120 + l.val))
      else if l.val = 4 then wd (word 30 124) ^^^ kc (0x1f#64 <<< 16)
      else if l.val = 20 then kc (0x80#64 <<< 56) else kc 0
    else wd (word l.val (24 * u - 1))⟩

/-- The block circuit of section 4 of specs/unregistered-keys.md. Its first field is 7, which matches the 2^7
steps of a lane. It has the five calls `blockUnit u` for `u` < 5 and the rows that `pairUp` makes from `blockAnds`. -/
def blockCirc : CCirc := ⟨7, (List.range 5).map blockUnit, pairUp blockAnds⟩

end Aggregate.Circuit.Unregistered
