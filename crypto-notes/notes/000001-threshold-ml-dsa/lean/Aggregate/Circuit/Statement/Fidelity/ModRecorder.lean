import Aggregate.Circuit.Statement.Fidelity.Lists
import Aggregate.Circuit.Statement.Fidelity.Small
import Aggregate.Circuit.Statement.Fidelity.Whole
/-! # The outer circuit: link 1, R7 and the parameters of the twelve systems

This module gives the parts of the outer circuit that differ from the shared recorders. These are link 1 of the inner
proof, which ties the digest words to the slot oracle (section 7 of specs/aggregate-inner-proof.md), and round R7 of
the arithmetic table, whose ranks start at slot 2^6. It also lists the six outer circuits with their system bytes and
the layouts of the twelve systems. Two tests follow: one ties a recording to its term list, and one bounds its sizes. -/
open Aggregate.Iop.Fidelity

open Aggregate.Iop.Fidelity

namespace Aggregate.Iop.Mod.Fidelity

namespace Link
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Tree
open Aggregate.Iop.Fidelity.Link (Point squares cut)

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- `point` squares the challenge `u` 14 times, which gives the 15 coordinates u, u^2, u^4, and so on. The word point `cw`
is the first 9 of them, and the slot point is the last 6, filled with zeros to `n` coordinates. It also keeps the 16
entries of the eq table of the word point's low 4 coordinates and the first 25 entries of the eq table of its
coordinates 4 to 8. -/
def point (u : Lc R) (n : Nat) : M R (Point R) := do
  let c ← squares O 14 u
  let lo ← eqFirst O (c.take 4) 16
  let blk ← eqFirst O ((c.take 9).drop 4) 25
  pure ⟨toList n (ofList (c.drop 9)), c.take 9, lo, blk⟩

/-- `pick` keeps entries 9 to 14 and 19 to 24 of a list `v` that has one value for each 16-word block of a plane block.
These are the blocks that hold the digest words. -/
def pick (v : List (Lc R)) : List (Lc R) := cut v 9 6 ++ cut v 19 6

/-- `value` computes the value of link 1 from the 10,272 digest words and refuses any other count. It weighs each word y
of a spare slot x by eq(cw, y) and folds the 64 slot values over the slot point. Spare slots 0 to 52 hold two entries
each, in blocks 9 to 14 and 19 to 24, slot 53 holds entry 106 in blocks 9 to 14 only, and later spare slots are zero. -/
def value (g : List (Lc R)) (p : Point R) : M R (Lc R) := do
  need (g.length == 10272)
  let d ← each O (List.range 642) fun b => dot O (cut g (16 * b) 16) p.lo
  let s ← each O (List.range 53) fun k => dot O (cut d (12 * k) 6 ++ cut d (12 * k + 6) 6) (pick p.blk)
  let t ← each O (List.range 1) fun k => dot O (cut d (12 * (53 + k)) 6) (cut p.blk 9 6)
  Paths.foldList O (s ++ t ++ List.replicate 10 []) (p.pl.take 6)

/-- `pushLinks` draws the challenge `u` of link 1 and builds its point and value. It returns that point and two links,
both at word base 7,168: link 0 on the row of the bit claim `l` with 10 word coordinates and its value, and link 1 on
the slot point with 9 word coordinates and the computed value. -/
def pushLinks (n : Nat) (l : Top.BitClaim R) (words : List (Lc R)) :
    T R (Point R × List (Top.Link R)) := do
  let u ← chal O
  let p ← lift (point O u n)
  let v ← lift (value O words p)
  pure (p, [⟨l.row, 7168, 10, l.value⟩, ⟨p.pl, 7168, 9, v⟩])

/-- `weight` gives the weight of link 1 at the bit point `ps` (6 coordinates) and the word point `pj` (9 coordinates), and
refuses other lengths. It is the product of prod_k (1 + ps_k (1 + X^(2^k))), the eq of the low 4 coordinates of `cw`
and `pj`, and the sum of eq(cw, y) eq(pj, y) over the blocks 9 to 14 and 19 to 24 of the rest. So a bit b of word y
weighs eq(cw, y) X^b when y lies in those blocks, and zero otherwise. -/
def weight (p : Point R) (ps pj : List (Lc R)) : M R (Lc R) := do
  need (ps.length == 6 && pj.length == 9)
  let f := (List.range 6).map fun k => add O (one O) (scale O (ps.getD k []) (O.ck (1 ^^^ 2 ^ 2 ^ k)))
  let here ← eqFirst O (pj.drop 4) 25
  let a ← eqEval O (p.cw.take 4) (pj.take 4)
  let b ← dot O (pick p.blk) (pick here)
  prod O (f ++ [a, b])

/-- `linkEval` gives the weight of a link at the point `ps ++ pj`. When `pj` has 10 coordinates it is link 0, with weight
eq(`here`, `ps ++ pj`); otherwise it is link 1, with the weight of `weight`. -/
def linkEval (p : Point R) (here ps pj : List (Lc R)) : M R (Lc R) :=
  if pj.length = 10 then eqEval O here (ps ++ pj) else weight O p ps pj

end Link

namespace Rows
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fidelity.Tree
open Aggregate.Iop.Fidelity.Rows hiding rankStart prefixSum rankEnd r7 rows

variable {R : Type} [Add R] [Mul R] (O : Ops R) (S : Rows.Shape)

/-- `rankStart` records the rank rows of R7 before its rounds, for a bitmap `bits` of 2^n bits and the n + 1 bits `sb` of
s. It requires s_n s_i = 0 for i < n, starts at p_0 = chi^(2^c), and sets p_(x+1) = p_x (1 + b_x (chi + 1)). It
requires p_S = prod_(i <= n) (1 + s_i (chi^(2^i) + 1)) and returns the steps p_x + p_(x+1) in rising order of x. -/
def rankStart (c : Nat) (chi : Lc R) (bits sb : List (Lc R)) : M R (List (Lc R)) := do
  need (bits.length == 2 ^ S.n && sb.length == S.n + 1)
  let _ ← seq (fun x => do
    let z ← mul O (ofList sb S.n) x
    assertZero z) (sb.take S.n)
  let p ← turns (fun x _ => Fidelity.sq O x) (List.range c) chi
  let r ← eachFold O bits (p, []) fun x b => do
    let f ← mulAdd O b (add O chi (one O)) (one O)
    let q ← mul O x.1 f
    pure (q, add O x.1 q :: x.2)
  let c ← eachFold O sb (chi, one O) fun x s => do
    let f ← mulAdd O s (add O x.1 (one O)) (one O)
    let chs ← mul O x.2 f
    let pw ← Fidelity.sq O x.1
    pure (pw, chs)
  assertEq O r.1 c.2
  pure r.2.reverse

/-- Here `p` has n coordinates, and `sb` holds the n + 1 bits of a count s <= 2^n, lowest first. `prefixSum` adds the sum
of eq(`p`, x) chi^x over x < s to the same sum over x < 2^c. For 2^c <= s in a binary field, this is the coefficient
cR of R7, the sum over the slots x with 2^c <= x < s. -/
def prefixSum (c : Nat) (p : List (Lc R)) (chi : Lc R) (sb : List (Lc R)) : M R (Lc R) := do
  let f ← eachFold O p (chi, []) (powerPair O)
  let pre ← eachFold O f.2 [one O] fun pre x => do
    let t ← mul O (pre.getLastD []) (add O x.1 x.2)
    pure (pre ++ [t])
  let s ← eachFold O (List.range p.length).reverse ([], one O) fun a j => do
    let x := f.2.getD j ([], [])
    let t ← mul O a.2 x.1
    let t ← mul O t (ofList pre j)
    let acc ← mulAdd O (ofList sb j) t a.1
    let fs ← mulAdd O (ofList sb j) (add O x.1 x.2) x.1
    let hi ← mul O a.2 fs
    pure (acc, hi)
  let all ← mulAdd O (ofList sb p.length) (ofList pre p.length) s.1
  let above ← prod O ((f.2.map Prod.fst).drop c)
  mulAdd O (ofList pre c) above all

/-- `rankEnd` closes R7 at the point `pt`. It computes cL from the steps and the bitmap and cR by `prefixSum`, and
requires cL B + cR D = `claim`, where B and D are the two read values `v 0` and `v 1`. -/
def rankEnd (c : Nat) (chi chip : Lc R) (step bits sb : List (Lc R)) (claim : Lc R) (pt : List (Lc R))
    (v : Pt R) : M R Unit := do
  let a ← rankLeft O chi chip step bits pt
  let b ← scope O (prefixSum O c pt chi sb)
  let d ← mul O (one O) (v 1)
  let x ← mul O a (v 0)
  let y ← mulAdd O b d x
  assertEq O y claim

/-- `r7` records R7 up to its check, with ranks that start at slot 2^c. It records the rank rows, runs n rounds of degree
2, reads the values B and D and checks them with `rankEnd`. It returns the point of the rounds and the two values. -/
def r7 (c : Nat) (chi chip : Lc R) (bits sb : List (Lc R)) : T R (Pt R × Pt R) := do
  let step ← lift (rankStart O S c chi bits sb)
  let o ← rounds O (polyRound O 2) (List.range S.n) []
  let v ← readEs O 2
  lift (rankEnd O c chi chip step bits sb o.1 (toList S.n o.2) (ofList v))
  pure (o.2, ofList v)

/-- `rows` records steps R2 to R8 of the arithmetic table, with the ranks of R7 starting at slot 2^`sp`. It returns the
six claims on the arithmetic table, in the order of R6's two, R4, R8 and R7's two. It also returns the three claims on
the wirings gamma, beta and alpha, each with the point of its place, the point of its entry and its value, as at the
end of section 6 of specs/aggregate-inner-proof.md. -/
def rows (sp : Nat) (ch : Chal R) (b : B2 R) (g : GClaims R) (clear0 clear1 bits sb : List (Lc R)) :
    T R (RowsOut R) := do
  let x ← r2 O S (ofList b.pt) b.lt
  let c ← r3 O S x.1 x.2.1
  let f ← r45 O S b g c
  let t ← r6 O S ch.eta f.2.1 f.2.2.1
  let r ← r7 O S sp ch.chi ch.chip bits sb
  let l ← lift (lastClaims O S ch clear0 clear1 r.1 r.2)
  pure ⟨[t.1, t.2, f.1, l.2, l.1.1, l.1.2],
    [⟨toList (S.lmc + 5) x.2.2.1, toList S.lc x.1, x.2.2.2⟩,
      ⟨toList (S.lc + 4) (without S.lc c.xp), toList S.lv1 f.2.1, f.2.2.2⟩,
      ⟨toList (S.lc + 4) (without S.lc c.pa), toList (S.l3 + 1) c.lp, c.va⟩]⟩

end Rows

namespace All
open Aggregate.Iop.Fidelity.Pins
open Aggregate.Iop.Fidelity.All (Circuit)

/-- `moved` adapts a size class of the ring digest to the key table of the module form. It adds 2 * 2^18 to the domain
`dl`, which turns 0x5800a + 2^8 nu into 0xd800a + 2^8 nu. It adds 8 words to each of `lw0` and `lw1`, so each half of
a key table row holds 16 more values. -/
def moved (c : Cls) : Cls := { c with dl := c.dl + 2 * 2 ^ 18, lw0 := c.lw0 + 8, lw1 := c.lw1 + 8 }

/-- `top` gives the numbers of an inner proof of the size class `c` on the stack `S`. It sets 10,272 digest words and a
nonce of 18 bits before the challenge `wr` of the ring check. -/
def top (c : Cls) (S : Stack) : Top.Pins := { c.top true S with clearWords := 10272, gW := 18 }

variable {R : Type} [Add R] [Mul R] (O : Ops R) (lb : R → Nat → R)

/-- `parts` gives the parts of the inner verifier for the size class `c`. It takes the shared parts and replaces R2 to R8
by `Rows.rows` with ranks from slot 2^6, and the links by `Link.pushLinks` and `Link.linkEval`. -/
def parts (c : Cls) : Top.Parts R (Link.Point R) (Opening.Out R) :=
  { Iop.Fidelity.All.parts O lb c true with
    rows := Rows.rows O c.rows 6, pushLinks := Link.pushLinks O c.n, linkEval := Link.linkEval O }

/-- `circuits` lists the six outer circuits, and `pairs` gives the two system bytes of each, small then fast. Each circuit
holds its size class with the key table's numbers, the height of the tree of shards, the count k of inner proofs (1 or
4), and the count 36 + 4 NV of statement words up to the end of the accumulator. The last three numbers are MU, MR and
4. -/
def circuits : List Circuit :=
  [⟨moved c8, 0, 1, 216, 20, 19, 4⟩, ⟨moved c8, 0, 4, 232, 22, 21, 4⟩,
    ⟨moved c10, 0, 1, 216, 20, 19, 4⟩, ⟨moved c10, 0, 4, 232, 22, 21, 4⟩,
    ⟨moved c12, 2, 1, 220, 21, 19, 4⟩, ⟨moved c12, 2, 4, 232, 22, 21, 4⟩]
@[inherit_doc circuits]
def pairs : List (Nat × Nat) := [(16, 18), (20, 22), (24, 26), (28, 30), (48, 50), (52, 54)]

/-- `verify` records the inner verifier of the circuit `x` on the message digest `digest`, the commitment `com` and the
bitmap `bits`. It uses the statement's salt, the numbers of `top` and the parts of `parts`. -/
def verify (x : Circuit) (_ : Nat) (digest com bits : List (Lc R)) :=
  Top.verify O (salt O) (top x.c x.S) (parts O lb x.c) [] digest com bits

/-- `whole` records the whole outer circuit of `x`. It runs the inner verifiers of `verify` on the statement and folds
their claims into the accumulator, as in section 8 of specs/aggregate-proof-system.md. -/
def whole (x : Circuit) := outerRows O x.dims x.S (verify O lb x) (Fold.fold O x.S x.cz)

/-- `circuitOf` gives the circuit of a system byte, and none for a byte that names no system. -/
def circuitOf (byte : Nat) : Option Circuit :=
  ((pairs.zip circuits).find? fun y => y.1.1 = byte || y.1.2 = byte).map Prod.snd

/-- `recording` gives the rows that the outer circuit of a system byte records. For any other byte it gives a record
marked bad. -/
def recording (byte : Nat) : Sh R :=
  match circuitOf byte with
  | some x => (whole O lb x {}).2
  | none => { bad := true }

end All

namespace Tie
open Aggregate.Iop.Fidelity.Tie hiding lays tie

/-- `lays` lists the layout of each of the twelve systems, keyed by its system byte. The two bytes of one circuit, small
and fast, share one layout. Each layout holds mu, 6, 0, nb, na, m - 5, sl, cut, MU, MR and 4, with the values of
section 10 of specs/aggregate-proof-system.md. -/
def lays : List (Nat × Lay) := [
  (16, ⟨20, 6, 0, 136, 1, 14, 8, 360448, 20, 19, 4⟩),
  (18, ⟨20, 6, 0, 136, 1, 14, 8, 360448, 20, 19, 4⟩),
  (20, ⟨22, 6, 0, 540, 2, 16, 9, 1441792, 22, 21, 4⟩),
  (22, ⟨22, 6, 0, 540, 2, 16, 9, 1441792, 22, 21, 4⟩),
  (24, ⟨20, 6, 0, 157, 1, 14, 8, 262144, 20, 19, 4⟩),
  (26, ⟨20, 6, 0, 157, 1, 14, 8, 262144, 20, 19, 4⟩),
  (28, ⟨22, 6, 0, 624, 2, 16, 9, 1048576, 22, 21, 4⟩),
  (30, ⟨22, 6, 0, 624, 2, 16, 9, 1048576, 22, 21, 4⟩),
  (48, ⟨20, 6, 0, 187, 1, 14, 9, 98304, 21, 19, 4⟩),
  (50, ⟨20, 6, 0, 187, 1, 14, 9, 98304, 21, 19, 4⟩),
  (52, ⟨22, 6, 0, 744, 2, 16, 10, 393216, 22, 21, 4⟩),
  (54, ⟨22, 6, 0, 744, 2, 16, 10, 393216, 22, 21, 4⟩)]

/-- `tie` tests the recording `s` of a system byte against the term list in `bytes`, read in its plain file form, with the
layout of that system and the data `P`. It is false if the byte names no system or the bytes do not parse. -/
def tie (byte : Nat) (bytes : List UInt8) (P : Cert) (s : Sh Q) : Bool :=
  match lays.lookup byte, Fidelity.Tie.read bytes with
  | some ly, some L => check valQ L ly P s
  | _, _ => false

end Tie

namespace Built
open Aggregate.Iop.Fidelity.Built (shortLog shortPath)

/-- `small` records the whole outer circuit of a system byte and requires `shortLog` of the log that the recording
returns. For each inner proof it requires `shortPath` of that proof's `hashed` and `kids`, `shortLog` of its own log,
at most 512 opened rows, and `shortPath` of each opened row. It is false for a byte that names no system. -/
def small (byte : Nat) : Bool :=
  match All.circuitOf byte with
  | some x =>
    let r := (All.whole ops Q.limb x {}).1
    shortLog r.2 && r.1.all fun l =>
      let os := l.left.rest.1.opened ++ l.left.rest.1.rest.opened
      shortPath l.hashed l.kids && shortLog l.left.rest.2.2.2 && decide (os.length ≤ 512) &&
        os.all fun o => shortPath o.row o.kids
  | none => false

end Built

end Aggregate.Iop.Mod.Fidelity
