import Aggregate.Circuit.Statement.Fidelity.InnerVerifier
/-! # The inner proof's opening in the circuit

This module defines the rows that the outer circuit records to run the opening of the inner proof, section 9 of specs/aggregate-inner-proof.md. It covers the
one form of schedule that all three size classes of the inner proof use:
two levels, so three boundaries, with group 1 joining at boundary 1. It reduces the claims of group 0 and group 1,
reads the transcript of the three boundaries, checks the query sets and their paths, and ends with the final check
against the last table. The loops over groups, boundaries and sets are written out turn by turn, and the module
imports no library. -/

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths
open Aggregate.Iop.Fidelity.Top (Weights PcsClaim)

/-- A group of oracles in the opening. `kappa` and `logMsg` are its numbers of column and row variables, `rate` is its
code's rate exponent and `queries` its count of queries. `oracles` lists, for each oracle, the numbers of its sent columns. -/
structure Grp where
  (kappa logMsg rate queries : Nat)
  oracles : List (List Nat)

/-- A level of the inner proof's opening. `fold` is the number of variables that the level folds, so that it commits the
running table as 2^`fold` columns. `rate` is the code's rate exponent, and `queries` is the number of queries at that
level. -/
structure Lvl where
  (fold rate queries : Nat)

/-- The schedule of the opening. `g0` and `g1` are the two groups, `a` and `b` the two levels, and `pow0`, `pow1`, `pow2`
the grinding bits of the three boundaries. `tag`, `dl` and `dn` are the tag and the domains of rows and nodes of the
trees, `basis` holds the words of the Cantor basis, and `unfrob` gives the tables of words that the ring switch uses. -/
structure Sched where
  (g0 g1 : Grp)
  (a b : Lvl)
  (pow0 pow1 pow2 tag dl dn : Nat)
  basis : List Nat
  unfrob : Nat → List Nat

/-- The number of variables left after boundary 1: the row variables of group 1, plus one for the join, less the fold of
level `b`. The last table `fin` has 2^`last` elements. -/
def Sched.last (S : Sched) : Nat := S.g1.logMsg + 1 - S.b.fold

/-- The tests that the schedule has the supported form. Both folds are at least 1, group 0 has `a.fold` more row variables
than group 1, level `b` leaves at least 3 variables, and `tag` is below 2^16. -/
def Sched.ok (S : Sched) : Bool :=
  1 ≤ S.a.fold && 1 ≤ S.b.fold && S.g1.logMsg + S.a.fold == S.g0.logMsg &&
    S.b.fold + 3 ≤ S.g1.logMsg + 1 && S.tag < 2 ^ 16

/-- The base-2 logarithm of the number of digests in the cap of a tree of depth `depth` with `queries` queries. It is one
more than the largest family, floor(log2 `queries`) + 1, but at most `depth`. -/
def capBits (queries depth : Nat) : Nat := min (queries.log2 + 1) depth

/-- The digests of a tree's cap in index order, computed from the words of the cap in the order in which the proof sends
them. The cap has 2^`capBits` digests, and `capOrder` undoes the bit-reversed order of the sent pairs. -/
def capOf {α : Type} (queries depth : Nat) (w : List α) : List (List α) :=
  capOrder (digestsOf (2 ^ capBits queries depth) w)

/-- The families of a set of queries: the positions below 64 of the set bits of `queries`, largest first. -/
def families (queries : Nat) : List Nat := (List.range 64).reverse.filter queries.testBit

/-- Tells whether some oracle of the group has columns that are not an aligned range. A range is aligned if it runs on
from its first column and either starts at a multiple of l = 2^min(`kappa`, 4) or stays within one block of l columns.
A loose group takes one weight for each column. -/
def Grp.loose (g : Grp) : Bool :=
  let l := 2 ^ min g.kappa 4
  g.oracles.any fun o => !(o == List.range' (o.headD 0) o.length &&
    (o.headD 0 % l == 0 || o.headD 0 % l + o.length ≤ l))

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- The sum of u^t x[t] over the list `x`, computed by Horner's rule from the last element. -/
def batch (u : Lc R) (x : List (Lc R)) : M R (Lc R) :=
  eachFold O x.dropLast.reverse (x.getLastD []) fun s v => mulAdd O s u v

/-- The table of eq at the first four coordinates of `r`, with 2^min(|r|, 4) entries. -/
def low (r : List (Lc R)) : M R (List (Lc R)) := eqFirst O (r.take 4) (2 ^ min r.length 4)

/-- A group after its reduction to one claim on words. `h` is the claim after the rounds over columns, `rho` the point of
rows then columns, `ch` the two challenges of the ring switch, and `col` the challenges of the rounds over columns. -/
structure Red (R : Type) where
  h : Lc R
  (rho ch col : List (Lc R))

/-- The end of a group's reduction. It draws the two challenges `ch`, computes h_grp = sum_i xi_i sum_z X^z frob^i(sl_z)
from the slices `s`, and runs `kappa` Plain rounds over the columns. It returns the claim, the point `rho`, the two
challenges and the column challenges. -/
def switch (S : Sched) (kappa : Nat) (rho s : List (Lc R)) : T R (Red R) := do
  lift (flush O)
  let ch ← chals O 2
  let t ← lift (do
    let t ← rsTarget O 32 S.unfrob ch s
    flush O
    pure t)
  let r ← plain O t kappa
  pure ⟨r.1, rho, ch, r.2⟩

/-- The rows of group 0's test on its slices: the extension of the 64 slices `s` at the bit point `pbit` must equal the
claim's value `v`. -/
def aligned (s pbit : List (Lc R)) (v : Lc R) : M R Unit := do
  let lo ← low O pbit
  let a ← foldListWith O s pbit lo
  assertEq O a v

/-- The reduction of group 0, whose one claim has points as its column and bit weights. It checks the lengths of the
points, draws the batching challenge u without using it, reads the 64 slices and tests them against the value. It then
runs `switch` with the point `prow ++ pcol`. -/
def reduce0 (S : Sched) (pcol pbit prow : List (Lc R)) (v : Lc R) : T R (Red R) := do
  lift (need (pcol.length == S.g0.kappa && pbit.length == 6 && prow.length == S.g0.logMsg))
  let _ ← chal O
  lift (flush O)
  let s ← readList O 64
  lift (aligned O s pbit v)
  switch O S S.g0.kappa (prow ++ pcol) s

/-- Tells whether a weight lives on `k` variables: a point of `k` coordinates, or a table of 2^`k` entries. -/
def fitsW (k : Nat) : Weights R → Bool
  | .eq p => p.length == k
  | .table t => t.length == 2 ^ k

/-- The value at `r` of a weight that is a table, as a list of one element; a weight that is a point gives the empty list.
`lo` is the table of eq at the low coordinates of `r`. -/
def tabled (r lo : List (Lc R)) : Weights R → M R (List (Lc R))
  | .eq _ => pure []
  | .table v => do
    let x ← foldListWith O v r lo
    pure [x]

/-- The product of the values at `pc` and `ps` of a claim's column and bit weights that are tables, or none if neither is
a table. -/
def tables (pc ps lc ls : List (Lc R)) (c : PcsClaim R) : M R (Option (Lc R)) := do
  let x ← tabled O pc lc c.wCol
  let y ← tabled O ps ls c.wBit
  if (x ++ y).isEmpty then pure none else do
    let p ← prod O (x ++ y)
    pure (some p)

/-- The point of a weight that is a point, or none for a table. -/
def pointOf : Weights R → Option (List (Lc R))
  | .eq p => some p
  | .table _ => none

/-- Multiplies one claim's running factor by eq(p[k], r[k]) if the claim has a point `p` on this part; a claim with no
point keeps its factor. A factor that does not exist yet starts at eq(p[k], r[k]). -/
def factorAt (r : List (Lc R)) (k : Nat) : Option (Lc R) × Option (List (Lc R)) → M R (Option (Lc R))
  | (a, none) => pure a
  | (none, some p) => pure (some (eq1 O (p.getD k []) (r.getD k [])))
  | (some x, some p) => do
    let y ← mul O x (eq1 O (p.getD k []) (r.getD k []))
    pure (some y)

/-- Applies `factorAt` at each coordinate of the point `r`, from the highest down, to the factors of all claims, where
`own` gives each claim's point. -/
def factors (r : List (Lc R)) (own : List (Option (List (Lc R)))) (a : List (Option (Lc R))) :
    M R (List (Option (Lc R))) :=
  eachFold O (List.range r.length).reverse a fun a k => seq (factorAt O r k) (a.zip own)

/-- The rows of group 1's test on its slices. It requires h = (sum_i u^i eq(prow_i, pr) wcol_i~(pc) wbit_i~(ps)) sl~(ps),
computing each claim's weight from its tables and points. It refuses if some claim ends with no factor. -/
def alignment (u h : Lc R) (pr pc ps s : List (Lc R)) (cs : List (PcsClaim R)) : M R Unit := do
  flush O
  let ls ← low O ps
  flush O
  let lc ← low O pc
  flush O
  let f ← foldListWith O s ps ls
  let a ← each O cs (tables O pc ps lc ls)
  let a ← factors O pr (cs.map fun c => some c.pRow) a
  let a ← factors O pc (cs.map fun c => pointOf c.wCol) a
  let a ← factors O ps (cs.map fun c => pointOf c.wBit) a
  need (a.all Option.isSome)
  let w ← batch O u (a.map fun x => x.getD [])
  assertMul w f h

/-- The reduction of group 1's nine claims. It checks that each claim's weights and row point fit the group, draws u,
batches the values, and runs Plain rounds over the rows, the columns and the six bit variables. It reads the 64
slices, runs `alignment`, and ends with `switch` at the point of rows then columns. -/
def reduce1 (S : Sched) (cs : List (PcsClaim R)) : T R (Red R) := do
  lift (need (cs.length == 9 && cs.all fun c =>
    fitsW S.g1.kappa c.wCol && fitsW 6 c.wBit && c.pRow.length == S.g1.logMsg))
  let u ← chal O
  let h ← lift (batch O u (cs.map (·.value)))
  let pr ← plain O h S.g1.logMsg
  let pc ← plain O pr.1 S.g1.kappa
  let ps ← plain O pc.1 6
  let s ← readList O 64
  lift (alignment O u ps.1 pr.2 pc.2 ps.2 s cs)
  switch O S S.g1.kappa (pr.2 ++ pc.2) s

/-- One term of the ring switch for one group: the product over coordinates of s_k + rho_k, taking the first `n`
coordinates of `s` as rows and the coordinates from `at'` on as columns. Since `s` holds one plus a root of the final
point, each factor is an eq factor. -/
def term (s rho : List (Lc R)) (n at' : Nat) : M R (Hx R) := do
  let f := List.zipWith (add O) (s.take n ++ s.drop at') rho
  let p ← prod O f.dropLast
  pure (.prod p (f.getLastD []))

/-- A step of the ladder of square roots. `s` holds the current roots of one plus each coordinate of the final point and
of the two column points. `x0` and `x1` hold the terms of groups 0 and 1 so far. -/
structure Rung (R : Type) where
  s : List (Lc R)
  (x0 x1 : List (Hx R))

/-- One step of the ladder: it appends to each group's terms the `term` at the roots `s`. Group 0 reads its `n0` row
coordinates and the columns from `n0` on, and group 1 its `n1` row coordinates and the columns from `n0 + k0` on. -/
def rung (rho0 rho1 : List (Lc R)) (n0 n1 k0 : Nat) (x0 x1 : List (Hx R)) (s : List (Lc R)) :
    M R (Rung R) := do
  let a ← term O s rho0 n0 n0
  let b ← term O s rho1 n1 (n0 + k0)
  pure ⟨s, x0 ++ [a], x1 ++ [b]⟩

/-- Evaluates Ring(0) and Ring(1) of the opening at the row point `p`, of which group 1 reads the first `n1` coordinates,
and at the column points `col0` and `col1`. It starts from one plus these coordinates, takes 63 successive square
roots by hint, and forms a term for each group at the start and after each root. `horner` then combines each group's
64 terms under its challenges `ch` into sum_i xi_i frob^i(term_i). -/
def ladders (r0 r1 : Red R) (n1 : Nat) (p col0 col1 : List (Lc R)) : M R (Lc R × Lc R) := do
  flush O
  let tab ← each O (r0.rho ++ r1.rho) (fix O)
  let step := rung O (tab.take r0.rho.length) (tab.drop r0.rho.length) p.length n1 col0.length
  let first ← step [] [] ((p ++ col0 ++ col1).map (compl O))
  let all ← eachFold O (List.range 63) first fun x _ => do
    let s ← each O x.s (sqrtHint O)
    step x.x0 x.x1 s
  flush O
  let a ← horner O 32 r0.ch fun i => all.x0.getD i (.lin [])
  flush O
  let b ← horner O 32 r1.ch fun i => all.x1.getD i (.lin [])
  flush O
  pure (a, b)

/-- What a boundary draws and reads from its nonce on. `words` are the drawn words that give the query indices, `gamma` is
the query challenge gq, and `ms` lists the rounds that follow, each as its two read coefficients and its challenge. -/
structure Drawn (R : Type) where
  words : List (Lc R)
  gamma : Lc R
  ms : List (Lc R × Lc R × Lc R)

/-- Reads a boundary from its nonce on: it grinds `pow` bits, draws ceil(t / 3) words and the challenge gq, and reads
`rounds` Plain rounds. -/
def drawn (pow t rounds : Nat) : T R (Drawn R) := do
  grind O pow
  let w ← seqT (fun _ => chalK O) (List.range ((t + 2) / 3))
  let g ← chal O
  let ms ← eachT O (List.range rounds) fun _ => readRound O
  pure ⟨w, g, ms⟩

/-- A boundary that commits a level. `cap` holds the words of the level's cap, `z` is the drawn sample point zd, `v` its
read value vd, and `d` the rest of the boundary. -/
structure Commit (R : Type) where
  cap : List (Lc R)
  (z v : Lc R)
  d : Drawn R

/-- Reads a boundary that commits level `lv` on `tot` variables: the digests of the cap, the sample point and its value,
then the nonce, draws and `lv.fold` rounds. -/
def commit (lv : Lvl) (tot pow t : Nat) : T R (Commit R) := do
  let cap ← readDigests O (2 ^ capBits lv.queries (tot - lv.fold + lv.rate))
  let z ← chal O
  let v ← readE O
  let d ← drawn O pow t lv.fold
  pure ⟨cap, z, v, d⟩

/-- The transcript of the three boundaries. `b0` and `b1` commit the two levels, `zj` is the challenge of the join, `fin`
the last table, and `b2` the last boundary. -/
structure Tape (R : Type) where
  (b0 b1 : Commit R)
  zj : Lc R
  fin : List (Lc R)
  b2 : Drawn R

/-- Reads the three boundaries. Boundary 0 commits level `a` over group 0's row variables, boundary 1 draws `zj` and
commits level `b` over group 1's row variables plus one, with the queries of level `a` and group 1. The last boundary
reads `fin` of 2^`last` elements, its nonce, draws and `last` rounds. -/
def tape (S : Sched) : T R (Tape R) := do
  lift (flush O)
  let b0 ← commit O S.a S.g0.logMsg S.pow0 S.g0.queries
  lift (flush O)
  let zj ← chal O
  let b1 ← commit O S.b (S.g1.logMsg + 1) S.pow1 (S.a.queries + S.g1.queries)
  lift (flush O)
  let fin ← readList O (2 ^ S.last)
  let b2 ← drawn O S.pow2 S.b.queries S.last
  lift (flush O)
  pure ⟨b0, b1, zj, fin, b2⟩

/-- A set of queries on binary trees over `n` row variables and the given `rate`. It holds the tag and domains, `n`, the
depth n + rate, the `capBits` of the cap, and one binary step for each height below the cap. It also holds the
families, whether its rows are words of a group (`words`), and the trees. -/
def querySet (S : Sched) (n rate queries : Nat) (words : Bool) (trees : List (Opened R)) :
    QuerySet R :=
  let capb := capBits queries (n + rate)
  ⟨const O S.tag, S.dl, S.dn, n, n + rate, capb, List.replicate (n + rate - capb) 1, families queries,
    words, trees⟩

/-- The table of column weights of a loose group, eq at the column point `col` over 2^`kappa` columns, or none for a group
that is not loose. -/
def weights (g : Grp) (col : List (Lc R)) : M R (Option (List (Lc R))) :=
  if g.loose then do
    let t ← scope O (eqFirst O col (2 ^ g.kappa))
    pure (some t)
  else pure none

/-- The set of queries of a group. For each oracle it records the count of its columns, its cap in index order from
`coms`, and its first column. If `w` holds a table, it also records the entries of that table at the oracle's columns. -/
def groupSet (S : Sched) (g : Grp) (coms : List (List (Lc R))) (w : Option (List (Lc R))) :
    QuerySet R :=
  querySet O S g.logMsg g.rate g.queries true ((g.oracles.zip coms).map fun x =>
    ⟨x.1.length, capOf g.queries (g.logMsg + g.rate) x.2, x.1.headD 0,
      w.map fun t => x.1.map fun i => t.getD i []⟩)

/-- The set of queries of a level on `n` row variables: one tree whose rows are 2^`fold` elements of four words each, with
its cap in index order from `cap`. -/
def levelSet (S : Sched) (lv : Lvl) (n : Nat) (cap : List (Lc R)) : QuerySet R :=
  querySet O S n lv.rate lv.queries false [⟨4 * 2 ^ lv.fold, capOf lv.queries (n + lv.rate) cap, 0, none⟩]

variable (salt : Nat → Lc R)

/-- The table of the high coordinates of a set, scaled by the inverse `i`. A loose set takes the one entry `i`, and any
other takes eq at `r` from coordinate 4 on, times `i`. -/
def high (loose : Bool) (i : Lc R) (r : List (Lc R)) : M R (List (Lc R)) :=
  if loose then pure [i] else eqTabScaled O (some i) (r.drop 4)

/-- The weight of the sample at `z`, divided by the challenges: (z + own[n - 1]) times the product over k of (z^(2^(k +
1)) + own[n - 2 - k]). Here `own` holds 1 + 1/r for the challenges r of the boundary's variables. -/
def sample (z : Lc R) (own : List (Lc R)) : M R (Lc R) := do
  let r ← scope O (turns (fun (x : Lc R × Lc R) o => do
    let y ← sq O x.1
    let e ← mul O x.2 (add O y o)
    pure (y, e)) own.dropLast.reverse (z, add O z (own.getLastD [])))
  pure r.2

/-- The contribution of a boundary with a sample: gamma (v + d (gamma u + s)), where s is the `sample` weight at the
boundary's `z`, `v` its value, gamma its query challenge and `u` the sum of its queries. -/
def sampled (b : Commit R) (own : List (Lc R)) (d u : Lc R) : M R (Lc R) := do
  let s ← mul O u b.d.gamma
  let e ← sample O b.z own
  let s ← mul O d (add O s e)
  mul O (add O s b.v) b.d.gamma

/-- Runs one boundary's Plain rounds from the claim t + x and returns the claim after them. -/
def claims (ms : List (Lc R × Lc R × Lc R)) (t x : Lc R) : M R (Lc R) :=
  turns (fun t m => do
    flush O
    nextClaim O t m.1 m.2.1 m.2.2) ms (add O t x)

/-- Fixed copies of the challenges, lowest position first. `r0`, `r1` and `r2` are the challenges of the three boundaries,
and `col0`, `col1` the column challenges of groups 0 and 1. -/
structure Fixed (R : Type) where
  (r0 r1 r2 col0 col1 : List (Lc R))

/-- Fixes the challenges of the three boundaries and the two groups' column challenges, and reverses each boundary's
challenges so that the lowest position comes first. -/
def fixed (t : Tape R) (g0 g1 : Red R) : M R (Fixed R) := do
  let of := fun (d : Drawn R) => d.ms.map (·.2.2)
  let tab ← each O (of t.b0.d ++ (of t.b1.d ++ (of t.b2 ++ (g0.col ++ g1.col)))) (fix O)
  let t1 := tab.drop t.b0.d.ms.length
  let t2 := t1.drop t.b1.d.ms.length
  let t3 := t2.drop t.b2.ms.length
  pure ⟨(tab.take t.b0.d.ms.length).reverse, (t1.take t.b1.d.ms.length).reverse,
    (t2.take t.b2.ms.length).reverse, t3.take g0.col.length, t3.drop g0.col.length⟩

/-- The final point p without the challenge that binds the join: the challenges of boundary 2, then those of boundary 1
but its top one, then those of boundary 0. -/
def Fixed.pt (f : Fixed R) : List (Lc R) := f.r2 ++ f.r1.dropLast ++ f.r0
/-- The challenge of boundary 1 at the top position, which binds the join. -/
def Fixed.top (f : Fixed R) : Lc R := f.r1.getLastD []

/-- The last table's value and the inverses. `los` holds the eq tables of the low coordinates of `col0`, `r0`, `col1`,
`r1` and `r2`, and `q` holds 1 + 1/p for each coordinate p of `pt`. `gv` is fin~ at `r2`, `igv` its inverse, `x` is 1
+ 1/top, `d` is gv x, and `id` is the inverse of gv x. -/
structure Scales (R : Type) where
  los : List (List (Lc R))
  q : List (Lc R)
  (gv igv x d id : Lc R)

/-- Computes the `Scales` from the fixed challenges and the last table `fin`, taking each inverse as a hint with a row
that fixes it. -/
def scales (f : Fixed R) (fin : List (Lc R)) : M R (Scales R) := do
  let los ← each O [f.col0, f.r0, f.col1, f.r1, f.r2] (low O)
  let gv ← scope O (foldListWith O fin f.r2 (los.getD 4 []))
  let q ← each O f.pt fun p => do
    let i ← inv O p
    pure (compl O i)
  let igv ← inv O gv
  let i ← inv O f.top
  let ix ← inv O (compl O i)
  let d ← mul O gv (compl O i)
  let id ← mul O igv ix
  pure ⟨los, q, gv, igv, compl O i, d, id⟩

/-- Binds the drawn index words of one boundary to the bits of the query indices of its sets, for the free and the fixed
bits of each set's families. -/
def bound (words : List (Lc R)) (fields : List (List (Lc R))) (sets : List (QuerySet R)) : M R Unit :=
  bindIndex O words fields (sets.flatMap fun s => freeBits s.depth s.fam)
    (sets.flatMap fun s => fixedBits s.depth s.fam)

/-- A boundary with one set of queries. It checks the queries' rows and paths against the cap, weighting them with gamma,
the low table `lo` and the high table at `r` scaled by `i`, and binds the index words. It returns the sum of the
queries and the values they hand on. -/
def oneSet (S : Sched) (s : QuerySet R) (loose : Bool) (i : Lc R) (r lo q : List (Lc R)) (d : Drawn R) :
    M R (Lc R × List (Qv R)) := do
  flush O
  let hi ← high O loose i r
  let c ← checkQueries O salt S.basis s lo hi q d.gamma []
  flush O
  bound O d.words c.2.1 [s]
  pure (c.1, c.2.2)

/-- Boundary 1, with level 0's set and then group 1's. Level 0's queries use the high table at `r0` scaled by `id`; group
1's use its column point scaled by `igv` and start from x times level 0's sum. It binds the index words of both sets
and returns the final sum and the values that each set hands on. -/
def twoSets (S : Sched) (s s' : QuerySet R) (f : Fixed R) (k : Scales R) (d : Drawn R) :
    M R (Lc R × List (Qv R) × List (Qv R)) := do
  flush O
  let hi ← high O false k.id f.r0
  let c ← checkQueries O salt S.basis s (k.los.getD 1 []) hi k.q d.gamma []
  flush O
  let hi' ← high O S.g1.loose k.igv f.col1
  let u ← mul O c.1 k.x
  let c' ← checkQueries O salt S.basis s' (k.los.getD 2 []) hi' k.q d.gamma u
  flush O
  bound O d.words (c.2.1 ++ c'.2.1) [s, s']
  pure (c'.1, c.2.2, c'.2.2)

/-- What leaves the opening without steering a row. `capA` and `capB` hold the words of the two levels' caps, and `set0`,
`setA`, `set1`, `setB` the values handed on by the queries of group 0, level 0, group 1 and level 1. -/
structure Out (R : Type) where
  (capA capB : List (Lc R))
  (set0 setA set1 setB : List (Qv R))

/-- The opened rows of all sets, each with the number of its tree: group 0's oracle is tree 1, group 1's two oracles are
trees 2 and 3, and the levels are trees 4 and 5. -/
def Out.opened (r : Out R) : List (Opn R) :=
  r.set0.map (·.opn 0 1) ++ r.setA.map (·.opn 0 4) ++ r.set1.map (·.opn 0 2) ++ r.set1.map (·.opn 1 3) ++
    r.setB.map (·.opn 0 5)

/-- Runs all that the opening does after the transcript: the fixed challenges, the weights and inverses, the queries of
the three boundaries, the samples of boundaries 0 and 1, and the rounds, with zj times group 1's claim added at
boundary 1. It adds each Ood and Rows term, times gv and divided by the later challenges, to the claim at its
boundary, so the last test is (Ring(0) (1 + top) + zj top Ring(1)) gv = h, where `ladders` gives the Ring terms, top
is the challenge that binds the join, gv is fin~ at the last challenges and h is this claim after all rounds. It
returns the two levels' caps and the values that the queries hand on. -/
def closing (S : Sched) (c1 : List (Lc R)) (c23 : List (List (Lc R))) (g0 g1 : Red R) (t : Tape R) :
    M R (Out R) := do
  let f ← fixed O t g0 g1
  let w0 ← weights O S.g0 f.col0
  let w1 ← weights O S.g1 f.col1
  let k ← scales O f t.fin
  let u0 ← oneSet O salt S (groupSet O S S.g0 [c1] w0) S.g0.loose k.id f.col0 (k.los.getD 0 []) k.q t.b0.d
  let a0 ← sampled O t.b0 k.q k.d u0.1
  let u1 ← twoSets O salt S (levelSet O S S.a S.g1.logMsg t.b0.cap) (groupSet O S S.g1 c23 w1) f k t.b1.d
  let a1 ← sampled O t.b1 (k.q.take S.g1.logMsg ++ [k.x]) k.gv u1.1
  let v ← mul O t.zj g1.h
  let u2 ← oneSet O salt S (levelSet O S S.b S.last t.b1.cap) false k.igv f.r1 (k.los.getD 3 []) k.q t.b2
  let s ← mul O u2.1 t.b2.gamma
  let s ← mul O k.gv s
  let a2 ← mul O s t.b2.gamma
  let h ← claims O t.b0.d.ms g0.h a0
  let h ← claims O t.b1.d.ms h (add O a1 v)
  let h ← claims O t.b2.ms h a2
  let ring ← ladders O g0 g1 S.g1.logMsg f.pt f.col0 f.col1
  let x ← mul O ring.1 (compl O f.top)
  let y ← prod O [ring.2, t.zj, f.top]
  assertMul (add O x y) k.gv h
  pure ⟨t.b0.cap, t.b1.cap, u0.2, u1.2.1, u1.2.2, u2.2⟩

/-- The opening of the inner proof in the circuit, on the caps of the three trees, group 0's claim `c` and group 1's
claims `cs`. It refuses unless the schedule passes `Sched.ok`, `c` has points as weights and each cap has 7 times
2^`capBits` words. It then reduces group 0 and group 1, reads the three boundaries and runs `closing`. -/
def verify (S : Sched) (c1 : List (Lc R)) (c : PcsClaim R) (c2 c3 : List (Lc R))
    (cs : List (PcsClaim R)) : T R (Out R) := do
  let w := fun (g : Grp) => 7 * 2 ^ capBits g.queries (g.logMsg + g.rate)
  lift (do
    need (S.ok && (pointOf c.wCol).isSome && (pointOf c.wBit).isSome)
    need (c1.length == w S.g0 && c2.length == w S.g1 && c3.length == w S.g1)
    flush O)
  let g0 ← reduce0 O S ((pointOf c.wCol).getD []) ((pointOf c.wBit).getD []) c.pRow c.value
  lift (flush O)
  let g1 ← reduce1 O S cs
  let t ← tape O S
  lift (closing O salt S c1 [c2, c3] g0 g1 t)

end Aggregate.Iop.Fidelity.Opening
