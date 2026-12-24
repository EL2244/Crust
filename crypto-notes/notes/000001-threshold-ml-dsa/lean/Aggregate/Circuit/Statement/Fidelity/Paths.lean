import Aggregate.Circuit.Statement.Fidelity.Gadgets
import Aggregate.Circuit.Statement.Fidelity.Transcript
/-! # Rounds, list folds, Merkle paths, caps and query indices in the circuit

This module defines the functions that record the circuit's rows for the inner verifier's rounds, folds of lists,
Merkle paths, caps and query indices. They serve the outer circuit when it runs the inner verifier, as section 5 of
specs/aggregate-proof-system.md describes. The query checks follow the opening of section 9 of specs/aggregate-inner-proof.md. A digest is a list of seven
linear forms, and `salt` gives the salt words under which the inner hash
runs. -/

namespace Aggregate.Iop.Fidelity.Paths

open Aggregate.Iop.Fidelity.Transcript

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- Runs `f` on each element of the list in order and threads the carried value through the turns. It works in the monad
that holds the transcript. -/
def turnsT {ι α : Type} (f : α → ι → T R α) : List ι → α → T R α
  | [], a => pure a
  | i :: l, a => do
    let b ← f a i
    turnsT f l b

/-- Runs `f` over `l` from `a` as `turnsT` does, but calls `flush` before each turn and once more after the last. It
returns the final carried value. -/
def eachFoldT {ι α : Type} (l : List ι) (a : α) (f : α → ι → T R α) : T R α := do
  let r ← turnsT (fun a i => do lift (flush O); f a i) l a
  lift (flush O)
  pure r

/-- Records one plain round's transcript steps. It reads two elements `c0` and `c2` with `readE`, then draws the challenge
`r` with `chal`. It returns `(c0, c2, r)`. -/
def readRound : T R (Lc R × Lc R × Lc R) := do
  let c0 ← readE O
  let c2 ← readE O
  let r ← chal O
  pure (c0, c2, r)

/-- Records one plain round on the claim `t`. It reads `c0` and `c2`, draws `r`, and makes the new claim from `t`, `c0`,
`c2` and `r` with `nextClaim`. It returns the new claim and `r`. -/
def round (t : Lc R) : T R (Lc R × Lc R) := do
  let m ← readRound O
  let c ← lift (nextClaim O t m.1 m.2.1 m.2.2)
  pure (c, m.2.2)

/-- Performs one `Plain` round. It reads `c0` and `c2`, draws `r`, and sets the claim to c0 + r (claim + c2 + r c2). It
puts `r` at the front of the list of challenges in `x`. -/
def plainStep (x : Lc R × List (Lc R)) : T R (Lc R × List (Lc R)) := do
  let m ← readRound O
  let a ← lift (mul O m.2.2 m.2.1)
  let b ← lift (mul O m.2.2 (add O (add O a m.2.1) x.1))
  pure (add O b m.1, m.2.2 :: x.2)

/-- Runs `n` `Plain` rounds from `claim`. It returns the last claim and the challenges, the last drawn first, which is the
lowest coordinate first. -/
def plain (claim : Lc R) (n : Nat) : T R (Lc R × List (Lc R)) :=
  eachFoldT O (List.range n) (claim, []) fun x _ => plainStep O x

/-- Hints the value `o` of the multilinear extension of four values `x 0` to `x 3` at coordinates `a` and `b`, where `p`
is a b. It records one group of rows stating that o + x 0 equals a (x0 + x1) + b (x0 + x2) + p (x0 + x1 + x2 + x3). -/
def foldFour (a b p : Lc R) (x : Nat → Lc R) : M R (Lc R) := do
  let o ← hintE O
  assertGroup O [a, b, p]
    [add O (x 0) (x 1), add O (x 0) (x 2), add O (add O (x 0) (x 1)) (add O (x 2) (x 3))]
    (add O o (x 0))
  pure o

/-- Evaluates the multilinear extension of `2^k` values at the coordinates `r 0` to `r (k - 1)`, where bit i of an index
pairs with `r i`. It binds the two highest coordinates at a time with `foldFour`, and the last single coordinate with
one multiply-add. -/
def foldDown (r : Nat → Lc R) : Nat → List (Lc R) → M R (Lc R)
  | 0, v => pure (v.getD 0 [])
  | 1, v => mulAdd O (r 0) (add O (v.getD 0 []) (v.getD 1 [])) (v.getD 0 [])
  | k + 2, v => do
    let p ← mul O (r k) (r (k + 1))
    let w ← each O (List.range (2 ^ k)) fun i =>
      foldFour O (r k) (r (k + 1)) p fun c => v.getD (i + c * 2 ^ k) []
    foldDown r k w

/-- Evaluates the list `g` of `2^|r|` elements at the point `r`, given `lo`, the table of eq on the first min(|r|, 4)
coordinates. It takes the dot product of each block of `g` with `lo` and folds the results over the remaining
coordinates with `foldDown`. It refuses unless the lengths of `g` and `lo` fit. -/
def foldListWith (g r lo : List (Lc R)) : M R (Lc R) := do
  let b := min r.length 4
  need (g.length == 2 ^ r.length && lo.length == 2 ^ b)
  let v ← each O (List.range (2 ^ (r.length - b))) fun i => dot O ((g.drop (i * 2 ^ b)).take (2 ^ b)) lo
  foldDown O (fun j => r.getD (b + j) []) (r.length - b) v

/-- Evaluates the list `g` at the point `r`, the sum of eq(r, j) g_j, as the final check of the opening needs for the last
list. It builds the eq table of the first four coordinates of `r` and calls `foldListWith`. -/
def foldList (g r : List (Lc R)) : M R (Lc R) := do
  let lo ← eqFirst O (r.take 4) (min g.length 16)
  foldListWith O g r lo

variable (salt : Nat → Lc R) (tag : Lc R)

/-- Hashes `n` words that the prover supplies with the inner hash, under `salt`, domain `dom` and `tag`. It returns the
words and their digest. -/
def hashRow (dom n : Nat) : M R (List (Lc R) × List (Lc R)) := do
  let h ← hashWith O salt dom tag (List.replicate n none) (fun _ _ b => pure b) ()
  pure (h.1, h.2.1)

/-- Cuts a list of words into its first `n` digests of seven words each. -/
def digestsOf {α : Type} (n : Nat) (w : List α) : List (List α) :=
  (List.range n).map fun j => (w.drop (7 * j)).take 7

/-- Makes one step of a tree path: it hashes a node's 2^e child digests, given as free words, under domain `dom` and
records that `cur` is the child that the selectors pick. It reuses the selectors in `given` when present and then
makes no bits; otherwise it makes new selectors and index bits. It returns the node's digest, the new bits, the
selectors and the node's words. -/
def climbSel (dom : Nat) (cur : List (Lc R)) (e : Nat) (given : Option (List (Lc R))) :
    M R (List (Lc R) × List (Lc R) × List (Lc R) × List (Lc R)) := do
  let h ← hashRow O salt tag dom (7 * 2 ^ e)
  match given with
  | some sel => do
    selected O e sel (digestsOf (2 ^ e) h.1) cur
    pure (h.2, [], sel, h.1)
  | none => do
    let s ← selectNew O e (digestsOf (2 ^ e) h.1) cur
    pure (h.2, s.1, s.2, h.1)

/-- The result of climbing a path. `row` holds the row's words, `bits` the index bits that the steps made, `sels` the
selectors of each step, `cur` the digest reached and `out` the value carried by the function run after each call of
the row's hash. `kids` holds the words of each node, lowest first; it is bookkeeping and fixes no row. -/
structure Path (R β : Type) where
  (row bits : List (Lc R))
  sels : List (List (Lc R))
  cur : List (Lc R)
  out : β
  kids : List (List (Lc R))

/-- Hashes a row of `wd` words under the row domain `dl`, running `f` after each call of the hash, then climbs one step
per entry of `steps` under the node domain `dn`. Each step takes `2^e` children for its entry `e`, and reuses the
selectors from `given` when present. It returns the `Path` that results. -/
def climbPathSel {β : Type} (dl dn wd : Nat) (steps : List Nat) (given : Option (List (List (Lc R))))
    (f : Nat → List (Lc R) → β → M R β) (b : β) : M R (Path R β) := do
  let h ← scope O (hashWith O salt dl tag (List.replicate wd none) f b)
  eachFold O steps.zipIdx ⟨h.1, [], [], h.2.1, h.2.2, []⟩ fun p e => do
    let c ← climbSel O salt tag dn p.cur e.1 (given.map fun g => g.getD e.2 [])
    pure { p with
      bits := p.bits ++ c.2.1, sels := p.sels ++ [c.2.2.1], cur := c.1, kids := p.kids ++ [c.2.2.2] }

/-- Climbs a path as `climbPathSel` does, with fresh selectors at every step and nothing run after the calls of the row's
hash. -/
def climbPath (dl dn wd : Nat) (steps : List Nat) : M R (Path R Unit) :=
  climbPathSel O salt tag dl dn wd steps none (fun _ _ b => pure b) ()

/-- Records that the digest `cur` is an entry of `group`, with new selectors. It returns the bits of the entry's place in
the group. -/
def selectCap (group : List (List (Lc R))) (cur : List (Lc R)) : M R (List (Lc R)) := do
  let s ← selectNew O group.length.log2 group cur
  pure s.1

/-- Recomposes up to 21 bits `b` into one word. It hints the word and ties it to the sum of 2^i times bit i by a row. -/
def indexField (b : List (Lc R)) : M R (Lc R) := do
  let s ← combK O b ((List.range 21).map (2 ^ ·))
  let f ← hintK O
  eqK O f s
  pure f

/-- Cuts the bits of a query index into runs of 21, lowest first, and makes one word of each with `indexField`. -/
def indexFields (bits : List (Lc R)) : M R (List (Lc R)) :=
  seq (indexField O) (chunks 21 bits.length bits)

/-- Lists the queries below `t` that drawn word `a` of `w` words serves: `a`, `a + w` and `a + 2 w`. Query q uses field q
/ w of its word, 21 bits wide. -/
def served (w t a : Nat) : List Nat := ((List.range 3).map fun i => a + i * w).filter (· < t)

/-- Builds the number that holds `g q` at bit 21 (q / w) for each query q that word `a` serves. -/
def spread (w t a : Nat) (g : Nat → Nat) : Nat :=
  (served w t a).foldl (fun m q => m ||| g q <<< (21 * (q / w))) 0

/-- Builds the linear form for field `k` of the queries that word `a` serves. It adds to `start` field `k` of each such
query that has one, times 2^(21 (q / w)). -/
def indexRow (w a k : Nat) (fields : List (List (Lc R))) (start : Lc R) : Lc R :=
  ((served w fields.length a).filter fun q => k < (fields.getD q []).length).foldl
    (fun s q => add O s (scale O ((fields.getD q []).getD k []) (O.ck (2 ^ (21 * (q / w)))))) start

/-- Ties the index `fields` of t queries to the w drawn `words`, as the opening's formula for a query index requires. One
AND per word and one zero row per word and field number state that the low bits of query q, as many as entry q of
`widths`, are the low bits of the 21-bit field q / w of word q mod w, and that the higher bits are entry q of `fixed`.
It refuses unless t > 0, `widths` and `fixed` have t entries, w = ceil(t / 3), each query has a field, each width is
at most 21, and each fixed part is a multiple of 2^width below 2^(21 times the query's count of fields). -/
def bindIndex (words : List (Lc R)) (fields : List (List (Lc R))) (widths fixed : List Nat) :
    M R Unit := do
  let w := words.length
  let t := fields.length
  need (0 < t && t == widths.length && t == fixed.length && w == (t + 2) / 3)
  need (fields.all fun f => !f.isEmpty)
  need ((List.range t).all fun q => widths.getD q 0 ≤ 21 && fixed.getD q 0 % 2 ^ widths.getD q 0 == 0 &&
    fixed.getD q 0 < 2 ^ (21 * (fields.getD q []).length))
  let most := (fields.map List.length).foldl max 0
  let known := fun a k => const O (spread w t a fun q => fixed.getD q 0 / 2 ^ (21 * k) % 2 ^ 21)
  let cut ← each O (List.range w) fun a =>
    and O (words.getD a []) (const O (spread w t a fun q => 2 ^ widths.getD q 0 - 1))
  let _ ← each O (List.range w) fun a => seq (fun k => zeroK O (indexRow O w a k fields
    (if k = 0 then add O (cut.getD a []) (known a 0) else known a k))) (List.range most)

/-- `rev j f` reverses the low `f` bits of `j`. Bit 0 of `j` becomes bit `f - 1` of the result, and bits of `j` from `f`
on are dropped. -/
def rev (j : Nat) : Nat → Nat
  | 0 => 0
  | f + 1 => j % 2 * 2 ^ f + rev (j / 2) f

/-- Reorders a cap of digests that arrives in pairs, as in section 9 of specs/aggregate-inner-proof.md. If the cap has
fewer than four entries, it is returned unchanged. Otherwise entry `i` of the result is entry 2 rev(i / 2) + i mod 2
of the input, with `rev` on log2(length) - 1 bits, which maps sent order to index order and, since `rev` is its own
inverse, back. -/
def capOrder {α : Type} (cap : List (List α)) : List (List α) :=
  if cap.length.log2 ≤ 1 then cap else (List.range cap.length).map fun i =>
    cap.getD (rev (i / 2) (cap.length.log2 - 1) * 2 + i % 2) []

/-- A tree that a set of queries opens. `wd` is the count of words in a row, `cap` the cap's digests in index order, and
`col0` the number of the tree's first column. `weights`, when present, gives a weight for each word of a row in place
of the column weights. -/
structure Opened (R : Type) where
  wd : Nat
  cap : List (List (Lc R))
  col0 : Nat
  weights : Option (List (Lc R))

/-- A set of queries on the trees in `trees`, hashed with the tag `tag` and the domains `dl` for rows and `dn` for nodes.
`n` is the count of factors in a query's weight, `depth` the bits of an index, `capb` the log2 of a cap's size,
`steps` the log2 arity of each tree step and `fam` the families. `words` is true when rows are words of a group and
false when they are elements of a level. -/
structure QuerySet (R : Type) where
  tag : Lc R
  (dl dn n depth capb : Nat)
  (steps fam : List Nat)
  words : Bool
  trees : List (Opened R)

/-- Lists each query as its family `f` and its stratum rev_f(j), for each family and each j below 2^f, in the order of the
queries. -/
def strata (fam : List Nat) : List (Nat × Nat) :=
  fam.flatMap fun f => (List.range (2 ^ f)).map fun j => (f, rev j f)

/-- Gives, for each query, the count of its index bits drawn from words: `depth` less its family. -/
def freeBits (depth : Nat) (fam : List Nat) : List Nat := (strata fam).map fun x => depth - x.1
/-- Gives, for each query, the fixed high part of its index: its stratum times 2^(depth - f). -/
def fixedBits (depth : Nat) (fam : List Nat) : List Nat :=
  (strata fam).map fun x => x.2 * 2 ^ (depth - x.1)

/-- The least power of two at or above `n`, and 1 for `n` at most 1. -/
def pow2 (n : Nat) : Nat := if n ≤ 1 then 1 else 2 ^ ((n - 1).log2 + 1)

/-- What one query hands on. `bits` holds its index bits, `sels` the selectors of its path in the first tree, `cur` the
digest reached in each tree and `parts` the partial weighted sums with the number of their weight. `rows` and `kids`
hold each tree's row and node words; they are bookkeeping and fix no row. -/
structure Qv (R : Type) where
  bits : List (Lc R) := []
  sels : Option (List (List (Lc R))) := none
  cur : List (List (Lc R)) := []
  parts : List (Nat × Lc R) := []
  rows : List (List (Lc R)) := []
  kids : List (List (List (Lc R))) := []

/-- An opened row: the number `tree` of its tree, all bits of its index, the row's words and the words of its nodes. -/
structure Opn (R : Type) where
  tree : Nat
  (bits row : List (Lc R))
  kids : List (List (Lc R))

/-- The row that query `v` opens in tree `i` of its set, labelled with the number `tree` that the caller gives. -/
def Qv.opn (v : Qv R) (i tree : Nat) : Opn R := ⟨tree, v.bits, v.rows.getD i [], v.kids.getD i []⟩

/-- Takes the dot product of the words `w` with the entries of `lo` from position p mod pow2(|lo|). It returns that sum
with the number p / pow2(|lo|) + i of its weight. -/
def part (lo : List (Lc R)) (p i : Nat) (w : List (Lc R)) : M R (Nat × Lc R) := do
  let d ← dot O w ((lo.drop (p % pow2 lo.length)).take w.length)
  pure (p / pow2 lo.length + i, d)

/-- The step after call `k` of a row's hash, whose words `w` start at word 16 k of the row. For a row of words, it appends
the dot product of `w` with the tree's `weights` from position 16 k, under weight number 0, or without weights the
`part` of `w` at column col0 + 16 k. For a row of elements it changes nothing. -/
def atCall (words : Bool) (t : Opened R) (lo : List (Lc R)) (k : Nat) (w : List (Lc R))
    (parts : List (Nat × Lc R)) : M R (List (Nat × Lc R)) :=
  if words then
    match t.weights with
    | some v => do
      let d ← dot O w ((v.drop (16 * k)).take w.length)
      pure (parts ++ [(0, d)])
    | none => do
      let x ← part O lo (t.col0 + 16 * k) 0 w
      pure (parts ++ [x])
  else pure parts

/-- Completes a query's index on its first tree. It hints the index bits above those of the path's steps, states that they
are bits, and keeps the path's selectors for the later trees. If selectors are already set, it changes nothing. -/
def topBits (depth : Nat) (v : Qv R) (p : Path R (List (Nat × Lc R))) : M R (Qv R) :=
  if v.sels.isSome then pure v else do
    let top ← seq (fun _ => hintK O) (List.range (depth - p.bits.length))
    allBits O top
    pure { v with bits := p.bits ++ top, sels := some p.sels }

/-- Joins a row's words four at a time into elements of E_4, cuts them into blocks of pow2(|lo|) elements, and makes a
`part` of each block from column `col0`. -/
def elemParts (t : Opened R) (lo row : List (Lc R)) : M R (List (Nat × Lc R)) := do
  let e ← seq (join O) (chunks 4 row.length row)
  let l := pow2 lo.length
  each O (List.range ((e.length + l - 1) / l)) fun a => part O lo t.col0 a ((e.drop (a * l)).take l)

/-- Gives no parts for a row of words, and the parts of `elemParts` for a row of elements. -/
def moreParts (words : Bool) (t : Opened R) (lo row : List (Lc R)) : M R (List (Nat × Lc R)) :=
  if words then pure [] else elemParts O t lo row

/-- Opens one tree for one query. It climbs the path with the query's shared selectors and `atCall`, completes the index
with `topBits`, and adds the parts of the row. It appends the digest reached, the row and the nodes to the query's
record. -/
def openTree (s : QuerySet R) (lo : List (Lc R)) (v : Qv R) (t : Opened R) : M R (Qv R) := do
  let p ← climbPathSel O salt s.tag s.dl s.dn t.wd s.steps v.sels (atCall O s.words t lo) v.parts
  let v ← topBits O s.depth v p
  let more ← moreParts O s.words t lo p.row
  pure { v with
    cur := v.cur ++ [p.cur], parts := p.out ++ more, rows := v.rows ++ [p.row]
    kids := v.kids ++ [p.kids] }

/-- Checks one query against the caps. With k = capb less its family, it makes selectors from the k index bits from
position depth - capb on, the lowest bits above those of the tree's steps. It states that the digest reached in each
tree is the selected entry of the block of 2^k cap digests that starts at its stratum times 2^k. -/
def capEntry (s : QuerySet R) (x : Nat × Nat) (v : Qv R) : M R Unit := do
  let k := s.capb - x.1
  let sel ← selectors O ((v.bits.drop (s.depth - s.capb)).take k)
  let _ ← seq (fun y : Opened R × List (Lc R) =>
    selected O k sel ((y.1.cap.drop (x.2 * 2 ^ k)).take (2 ^ k)) y.2) (s.trees.zip v.cur)

/-- Runs `capEntry` for each query, family by family, numbering the queries from 0. It returns the count of queries. -/
def caps (s : QuerySet R) (qs : List (Qv R)) : M R Nat :=
  eachFold O s.fam 0 fun q0 f => do
    let _ ← each O (List.range (2 ^ f)) fun j => capEntry O s (f, rev j f) (qs.getD (q0 + j) {})
    pure (q0 + 2 ^ f)

/-- Computes q_b + cm(x >> b), where the bits of x come from the query and `basis` lists the words of the Cantor basis. -/
def factor (basis : List Nat) (q bits : List (Lc R)) (b : Nat) : M R (Lc R) := do
  let c ← combK O (bits.drop b) basis
  pure (add O (q.getD b []) c)

/-- One turn of the sum over queries. It makes the query's index fields, the product `pr` of its first n - 1 factors and
its last factor `top`. The new sum is gamma times the old sum, plus `pr` times `top`, plus each part times its weight
in `hi`. -/
def batch (basis : List Nat) (n : Nat) (hi q : List (Lc R)) (gamma : Lc R)
    (x : Lc R × List (List (Lc R))) (v : Qv R) : M R (Lc R × List (List (Lc R))) := do
  let field ← indexFields O v.bits
  let y ← seq (factor O basis q v.bits) (List.range (n - 1))
  let pr ← prod O y
  let top ← factor O basis q v.bits (n - 1)
  let u ← dot O (gamma :: pr :: v.parts.map fun p => hi.getD p.1 []) (x.1 :: top :: v.parts.map (·.2))
  pure (u, x.2 ++ [field])

/-- With l the `pow2` of the length of `lo`, it requires 2 <= n, n <= |q|, n <= depth + 1, l <= 16, the sum of `steps`
plus `capb` equal to `depth`, at least one tree, each family at most `capb`, and caps of 2^capb digests. A tree with
`weights` needs rows of words, one weight per word and a non-empty `hi`. A tree without them needs, for rows of words,
`col0` a multiple of l with l = 16 or wd <= l, or else col0 mod l + wd <= l, and for rows of elements `col0` = 0 and a
single tree. -/
def shapeOk (s : QuerySet R) (lo hi q : List (Lc R)) : Bool :=
  let l := pow2 lo.length
  2 ≤ s.n && l ≤ 16 && s.steps.sum + s.capb == s.depth && s.n ≤ q.length && s.n ≤ s.depth + 1 &&
    !s.trees.isEmpty && s.fam.all (· ≤ s.capb) && s.trees.all fun t => t.cap.length == 2 ^ s.capb &&
      match t.weights with
      | some w => s.words && w.length == t.wd && !hi.isEmpty
      | none => if s.words then
          (t.col0 % l == 0 && (l == 16 || t.wd ≤ l) || t.col0 % l + t.wd ≤ l)
        else t.col0 == 0 && s.trees.length == 1

/-- Checks a set of queries of the opening. It refuses unless `shapeOk` holds, opens every tree for each query, checks the
caps, and accumulates the weighted sum from `u` with `batch`. It returns the sum, each query's index fields and what
each query handed on. -/
def checkQueries (basis : List Nat) (s : QuerySet R) (lo hi q : List (Lc R)) (gamma u : Lc R) :
    M R (Lc R × List (List (Lc R)) × List (Qv R)) := do
  need (shapeOk s lo hi q)
  let qs ← each O (strata s.fam) fun _ => turns (openTree O salt s lo) s.trees {}
  let _ ← caps O s qs
  let r ← eachFold O qs (u, []) (batch O basis s.n hi q gamma)
  pure (r.1, r.2, qs)

end Aggregate.Iop.Fidelity.Paths
