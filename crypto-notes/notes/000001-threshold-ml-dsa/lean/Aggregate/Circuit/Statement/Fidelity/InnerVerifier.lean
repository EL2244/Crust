import Aggregate.Circuit.Statement.Fidelity.Outer
import Aggregate.Circuit.Statement.Fidelity.Paths
/-! # Rows of the inner verifier

This module builds the rows by which the outer circuit runs the inner verifier on one transcript. It covers the
statement and start of section 4 of specs/aggregate-inner-proof.md, the transcript side of the ring check of section
5 with the queries to the key table, the samples of the oracles, and the placing of the claims of section 10 in the
stack of tables. The draws of R0 and rounds R1 to R8 of section 6, the link of section 7, the Boolean half of section
8 and the opening of section 9 are parameters given by `Parts`, and `verify` returns the claims on the stacked tables
and on the message table. The last definition, `lanesOf`, names the 27 message words of a
statement that carries the message words in place of a message digest. These words directly follow
the bitmaps in the statement. -/

namespace Aggregate.Iop.Fidelity

namespace Top

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths

/-- Weights on the columns or bits of a claim on an oracle. The constructor `eq` gives the weights eq(p, .) at the point
`p`. The constructor `table` lists the weights `w` one by one. -/
inductive Weights (R : Type)
  | eq (p : List (Lc R))
  | table (w : List (Lc R))

/-- A claim (wcol, wbit, prow, value) on an oracle, as in section 9 of specs/aggregate-inner-proof.md. `wCol` and `wBit`
weigh the columns and the bits, and `pRow` is the row point. `value` is the claimed sum. -/
structure PcsClaim (R : Type) where
  (wCol wBit : Weights R)
  pRow : List (Lc R)
  value : Lc R

/-- The challenges that R0 of section 6 draws. `eta` holds eta_0 to eta_8, and `chi`, `chip` and `etap` hold chi, chi' and
eta'. `zeta` and `xi` hold the points of powers of u0 and u1. -/
structure Chal (R : Type) where
  eta : List (Lc R)
  (chi chip etap : Lc R)
  (zeta xi : List (Lc R))

/-- What round R1 of section 6 leaves. `pt` is the point xi', including its half coordinate. `lt`, `ll`, `nl`, `rt` and
`rk` are the read values LT, LL0, NL0, Rt and Rk. -/
structure B2 (R : Type) where
  pt : List (Lc R)
  (lt ll nl rt rk : Lc R)

/-- A claim on a wiring table. `row` and `col` are the row and column points. `value` is the claimed value of the table's
extension there. -/
structure Wire (R : Type) where
  (row col : List (Lc R))
  value : Lc R

/-- A claim on the arithmetic table `O3`. `wcol` and `wbit` list the column and bit weights, and `prow` is the row point.
`value` is the claimed sum. -/
structure C3Claim (R : Type) where
  (wcol wbit prow : List (Lc R))
  value : Lc R

/-- The two claims that the link of section 7 hands to R5. `g` holds the point gp with the value Gv. `gk` holds the point
kp with the value Kv. -/
structure GClaims (R : Type) where
  (g gk : List (Lc R) × Lc R)

/-- What rounds R2 to R8 of section 6 of specs/aggregate-inner-proof.md leave. `c3` holds the claims on O3. `wires` holds
the claims on the wirings gamma, beta and alpha, in this order. -/
structure RowsOut (R : Type) where
  c3 : List (C3Claim R)
  wires : List (Wire R)

/-- A bit claim of `Bottom` in section 1 of specs/aggregate-inner-proof.md. `row`, `word` and `bit` are the row, word and
bit points. `value` is the claimed value. -/
structure BitClaim (R : Type) where
  (row word bit : List (Lc R))
  value : Lc R

/-- What the link of section 7 leaves, with `l` the claim of link 0 on the plane block: its slot point, word point, bit
point and the value VL. `kKey`, `kU`, `kPi`, `kHalf` and `kValue` give the claim on O2: its key point, its point on l,
its point on pi, its half and the value VK. `gPt`, `gValue`, `gkPt` and `gkValue` give the claims (gp, Gv) and (kp,
Kv) for R5, and `omega` is the claim on the table omega. -/
structure LinkOut (R : Type) where
  l : BitClaim R
  (kKey kU kPi : List (Lc R))
  kValue : Lc R
  gPt : List (Lc R)
  gValue : Lc R
  gkPt : List (Lc R)
  (gkValue kHalf : Lc R)
  omega : Wire R

/-- A link that the Boolean half of section 8 absorbs and weighs. `tau` is its slot point and `value` its value. `base` is
the first word that it covers and `logLen` the count of its word coordinates. -/
structure Link (R : Type) where
  tau : List (Lc R)
  (base logLen : Nat)
  value : Lc R

/-- The first claim on `O1`, drawn at the start. `tau` is the slot point p1s and `pJ` the word point p1w. `value` is the
read value v1. -/
structure Binding (R : Type) where
  (tau pJ : List (Lc R))
  value : Lc R

/-- The state of an inner verifier after its start, without the transcript. `root` holds the cap of `O1`, and `bind` holds
the first claim on `O1`. `pub` holds the message words that the start absorbed, or nothing. -/
structure Session (R : Type) where
  root : List (Lc R)
  bind : Binding R
  pub : List (Lc R)

/-- The claim on the tables `T` and `Kc` that the Boolean half leaves. `row` is the point zc and `col` the point (pj, ps).
`lambda` is the challenge lb and `value` the value (1 + lb) Tv + lb e0 Kv. -/
structure TableClaim (R : Type) where
  (row col : List (Lc R))
  (lambda value : Lc R)

/-- The claim on the message table that the Boolean half leaves. `slot` is the slot point zo and `row` the point zc.
`value` is the value Mv. -/
structure MessageClaim (R : Type) where
  (slot row : List (Lc R))
  value : Lc R

/-- What the Boolean half hands on before the opening. `main` is the claim of group 0 on `O1`, and `table` is the claim on
the tables `T` and `Kc`. `message` holds the claim on the message table when the messages enter as the message digest,
and nothing otherwise. -/
structure Closed (R : Type) where
  main : PcsClaim R
  table : TableClaim R
  message : Option (MessageClaim R)

/-- The parts of the inner verifier that this module takes as given: `draw` makes the draws of R0, `r1` runs R1, `link`
runs section 7, and `rows` runs R2 to R8 on the clear regions of both halves, the bits of the bitmap and the bits of
s. `pushLinks` takes link 0's claim and the digest words and returns a drawn point of type `P` with the links, and
`linkEval` evaluates a link weight at (ps, pj) from that point and the point `at'`. `boolean` runs section 8 through
the end of its closing rounds, and `opening` runs section 9 on the cap and claim of group 0, the caps of O2 and O3 and
the claims of group 1, and returns in `G` what it read and hashed. -/
structure Parts (R P G : Type) where
  draw : T R (Chal R)
  r1 : Chal R → T R (B2 R)
  link : (xi : List (Lc R)) → (ll nl : Lc R) → T R (LinkOut R)
  rows : Chal R → B2 R → GClaims R → (clear0 clear1 bits sBits : List (Lc R)) → T R (RowsOut R)
  pushLinks : BitClaim R → (clearWords : List (Lc R)) → T R (P × List (Link R))
  linkEval : P → (at' ps pj : List (Lc R)) → M R (Lc R)
  boolean : Session R → List (Link R) → (count : Lc R) →
    (linkEval : Nat → (ps pj : List (Lc R)) → M R (Lc R)) → T R (Closed R)
  opening : (cap1 : List (Lc R)) → PcsClaim R → (cap2 cap3 : List (Lc R)) → List (PcsClaim R) → T R G

/-- The numbers of a size class: `n` is nu, `tag`, `vk`, `pre` and `pad` fix the transcript's start, and `clearWords` and
`saltWords` count the digest words and the prover's salt words. `gW`, `gR`, `gSlot`, `gPhi`, `gReg`, `gRound` and
`gR0` are the bits of the nonces, `queries` is t, and `capLog`, `lnc`, `innerTag`, `dl`, `dn`, `lw0`, `lw1` and
`steps` fix the key table's cap, index, hashing, row halves and tree. `cap1`, `cap2` and `cap3` count the digests of
the oracles' caps, `clearAt` and `clearEnd` place the clear items, `kept` lists the sent columns of O3, `ty0` is the
number of the first fixed table, `stack` is the stack layout, and the other fields are lengths of points. -/
structure Pins where
  (n tag pad clearWords saltWords : Nat)
  (vk pre : List Nat)
  (gW gR gSlot gPhi gReg gRound gR0 queries capLog lnc innerTag dl dn lw0 lw1 : Nat)
  steps : List Nat
  (cap1 cap2 cap3 logWords logMsg kappa clearEnd lr half piRows : Nat)
  (clearAt kept : List Nat)
  (lc lmc lm lv1 l3 ty0 : Nat)
  stack : Stack

variable {R : Type} [Add R] [Mul R] (O : Ops R) (salt : Nat → Lc R) (p : Pins)

/-- Runs the transcript program `q` between two calls of `flush`. Its rows thus form a scope of their own. -/
def scopeT {α : Type} (q : T R α) : T R α := do
  lift (flush O)
  let r ← q
  lift (flush O)
  pure r

/-- The clear items of both halves, in transcript order. Each item pairs its words in half 0 with its words in half 1. -/
abbrev Both (R : Type) := List (List (Lc R) × List (Lc R))

/-- The draw ChalF: `Squeeze(7)` then `Squeeze(2)`, nine words in all. -/
def chalF : T R (List (Lc R)) := do
  let a ← squeeze O 7
  let b ← squeeze O 2
  pure (a ++ b)

/-- One ChalF draw as one clear item. Both halves receive the same nine words. -/
def drawn : T R (Both R) := do
  let x ← chalF O
  pure [(x, x)]

/-- The read `Both(a, b)`: `a` values of five words for half 0, a `Boundary`, then `b` values for half 1. It pairs the
values, and half 1's missing `a - b` values are zero. -/
def readAB (a b : Nat) : T R (Both R) := do
  let x ← seqT (fun _ => readKs O 5) (List.range a)
  boundary O
  let y ← seqT (fun _ => readKs O 5) (List.range b)
  pure (x.zip (y ++ List.replicate (a - b) (List.replicate 5 [])))

/-- Reads `Both(a, b)`, grinds with `g` bits and draws one ChalF. It returns the read items followed by the drawn item. -/
def readDraw (a b g : Nat) : T R (Both R) := do
  let m ← readAB O a b
  grind O g
  let x ← drawn O
  pure (m ++ x)

/-- The ring check of section 5 up to the sample of `O2`, without the items of s. It draws wr after a grind and tf, reads
quot and draws r, runs the `n` slot rounds, and reads the 18 values before it draws phi. It returns these clear items
in order. -/
def frontA : T R (Both R) := do
  grind O p.gW
  let w ← drawn O
  let tf ← eachT O (List.range p.n) fun _ => drawn O
  let mq ← readDraw O 256 256 p.gR
  let rs ← eachT O (List.range p.n) fun _ => readDraw O 3 2 p.gSlot
  let v ← readDraw O 18 11 p.gPhi
  pure (w ++ tf.flatten ++ mq ++ rs.flatten ++ v)

/-- The set bits f of the query count, from `capLog` down. Each is one family of queries to the key table, the largest
first. -/
def families : List Nat := (List.range (p.capLog + 1)).reverse.filter p.queries.testBit

/-- This opens the key table for member `j` of family `f` with the drawn word `w`: it climbs the path from the row, and
`selectCap` matches the digest at the top against one of the 2^(capLog - f) cap entries that start at j 2^(capLog -
f). It masks `w` to bits 0 to 12 - f and the `lnc` bits from bit 16, and requires the result to equal the first 13 -
capLog path bits placed from bit 0, the next `lnc` path bits from bit 16 and the cap bits from bit 13 - capLog. It
returns the row, the nodes of the path and the index bits: the path bits, the cap bits and the f bits of `j` on top. -/
def query (cap : List (List (Lc R))) (f j : Nat) (w : Lc R) : M R (Opn R) := do
  let path ← climbPath O salt (const O p.innerTag) p.dl p.dn (p.lw0 + p.lw1) p.steps
  let sc := p.capLog - f
  let cb ← selectCap O ((cap.drop (j * 2 ^ sc)).take (2 ^ sc)) path.cur
  let rc := 13 - p.capLog
  let pw := (List.range rc).map (2 ^ ·) ++ (List.range p.lnc).map (fun i => 2 ^ (16 + i)) ++
    (List.range sc).map fun t => 2 ^ (rc + t)
  let cut ← and O w (const O (2 ^ (13 - f) - 1 + (2 ^ p.lnc - 1) * 2 ^ 16))
  let comb ← combK O (path.bits ++ cb) pw
  eqK O cut comb
  pure { tree := 0, bits := path.bits ++ cb ++ bitForms O j f, row := path.row, kids := path.kids }

/-- Cuts the words of a key table row into its two halves. Half 0 takes the first `lw0` words, and half 1 the rest, filled
with zeros to the same length. -/
def halvesOf (w : List (Lc R)) : List (Lc R) × List (Lc R) :=
  (w.take p.lw0, resize (w.drop p.lw0) p.lw0)

/-- Grinds with `gReg` bits, draws the query words of each family with ChalW, 2^f for family f, then draws mq with ChalF.
It returns the words by family and mq as a clear item. -/
def queryDraws : T R (List (List (Lc R)) × Both R) := do
  grind O p.gReg
  let ws ← seqT (fun f => seqT (fun _ => chalK O) (List.range (2 ^ f))) (families p)
  let mu ← drawn O
  pure (ws, mu)

/-- Runs `query` for every member of every family with its drawn word. It returns all openings, family by family. -/
def openings (cap : List (List (Lc R))) (ws : List (List (Lc R))) : M R (List (Opn R)) := do
  let r ← seq (fun x => each O x.2.zipIdx fun q => query O salt p cap x.1 q.2 q.1) ((families p).zip ws)
  pure r.flatten

/-- The rounds on keys of section 5: `6 + n` rounds, each a `Both(2, 2)`, a grind and a ChalF draw. Then it reads fs and
us as `Both(2, 2)`, and returns all these clear items in order. -/
def registry : T R (Both R) := do
  let rs ← eachT O (List.range (6 + p.n)) fun _ => readDraw O 2 2 p.gRound
  let fu ← readAB O 2 2
  pure (rs.flatten ++ fu)

/-- The sample `Sample(o)` of section 4. It reads the oracle's cap of `digests` digests, draws the row, bit and column
coordinates, and reads the value. The claim has `eq` weights on the column coordinates with `o` appended, `eq` weights
on the six bit coordinates, and the row coordinates as its row point. -/
def readOracle (o digests : Nat) : T R (List (Lc R) × PcsClaim R) := do
  let cap ← readDigests O digests
  let pt ← chals O (p.logMsg + 6 + p.kappa - 1)
  let v ← readE O
  pure (cap, ⟨.eq (pt.drop (p.logMsg + 6) ++ [const O o]), .eq ((pt.drop p.logMsg).take 6),
    pt.take p.logMsg, v⟩)

/-- The bits of s as clear items, the top bit first. Each item has five words with the bit in word 0, the same in both
halves. -/
def sItems (sBits : List (Lc R)) : Both R := sBits.reverse.map fun b => (resize [b] 5, resize [b] 5)

/-- The ring check of section 5 through the rounds on keys. It returns the clear items after those of s, with each opened
row split into halves after mq, then the cap and sample claim of `O2`, and the openings of the key table. -/
def front (cap : List (List (Lc R))) :
    T R (Both R × (List (Lc R) × PcsClaim R) × List (Opn R)) := do
  let a ← frontA O p
  let o ← readOracle O p 0 p.cap2
  let q ← queryDraws O p
  let rows ← lift (openings O salt p cap q.1)
  let r ← registry O p
  pure (a ++ q.2 ++ rows.map (fun x => halvesOf p x.row) ++ r, o, rows)

/-- Takes the `n + 1` bits of s by hint, requires them Boolean, and recomposes the count s. It also splits each bitmap
word into bits, and returns the bits of s, the count and the bitmap's bits. -/
def counted (bitmap : List (Lc R)) : M R (List (Lc R) × Lc R × List (Lc R)) := do
  let sBits ← scope O do
    let b ← seq (fun _ => hintK O) (List.range (p.n + 1))
    allBits O b
    pure b
  let cnt ← combK O sBits ((List.range (p.n + 1)).map (2 ^ ·))
  let bs ← each O bitmap (bits O)
  pure (sBits, cnt, bs.flatten)

/-- The statement st of section 4 with its pad. It is the constant prefix, `com`, the bitmap, the count, the message
digest words (or none) and `pad` zero words. -/
def statement (com bitmap : List (Lc R)) (cnt : Lc R) (digest : List (Lc R)) : List (Lc R) :=
  p.pre.map (const O) ++ com ++ bitmap ++ [cnt] ++ digest ++ List.replicate p.pad []

/-- The start of section 4 after `Init`. It absorbs `vk`, the message words, the length of st plus the digest words, and
st, then reads the digest words, the prover's salt words and the cap of `O1`, draws p1s and p1w, and reads v1. It
returns the session, the digest words and the salt words. -/
def start (lanes st : List (Lc R)) : T R (Session R × List (Lc R) × List (Lc R)) := do
  let _ ← scopeT O (seqT (absorb O)
    (p.vk.map (const O) ++ lanes ++ [const O (st.length + p.clearWords)] ++ st))
  let cw ← readCalls O (p.clearWords / 16)
  let sw ← readKs O p.saltWords
  let root ← readDigests O p.cap1
  let tau ← chals O p.n
  let pJ ← chals O p.logWords
  let v ← readE O
  pure (⟨root, ⟨tau, pJ, v⟩, lanes⟩, cw, sw)

/-- Overwrites the list `v` with `w` from position `a` on. The entries before `a` and after the end of `w` stay. -/
def writeAt (v : List (Lc R)) (a : Nat) (w : List (Lc R)) : List (Lc R) :=
  v.take a ++ w ++ v.drop (a + w.length)

/-- One half's region CLEAR of R8, filled with the clear items alone. It starts from `clearEnd` zero words and writes each
clear item at its offset in `clearAt`. -/
def region (items : List (List (Lc R))) : List (Lc R) :=
  (items.zip p.clearAt).foldl (fun v x => writeAt v x.2 x.1) (List.replicate p.clearEnd [])

/-- Holds when there is one offset for each item and each item ends within `clearEnd` words. The circuit refuses to build
otherwise. -/
def regionFits (items : List (List (Lc R))) : Bool :=
  items.length == p.clearAt.length && (items.zip p.clearAt).all fun x => x.2 + x.1.length ≤ p.clearEnd

variable {P G : Type} (Z : Parts R P G)

/-- Grinds with `gR0` bits, draws the challenges of R0 of section 6 and runs R1. It then runs the link of section 7 on the
first 11 coordinates and the half coordinate of xi' with LL0 and NL0, and then R2 to R8 with the clear regions, the
bits and the link's claims for R5. R1, the link and R2 to R8 each run in a scope of their own, and the result is the
output of the link and of the rows. -/
def machine (clear0 clear1 bits sBits : List (Lc R)) : T R (LinkOut R × RowsOut R) := do
  grind O p.gR0
  let ch ← Z.draw
  let b ← scopeT O (Z.r1 ch)
  let lo ← scopeT O (Z.link (b.pt.take 11 ++ b.pt.drop p.lr) b.ll b.nl)
  let out ← scopeT O (Z.rows ch b ⟨(lo.gPt, lo.gValue), (lo.gkPt, lo.gkValue)⟩ clear0 clear1 bits sBits)
  pure (lo, out)

/-- The link's claim on `O2` as a claim of group 1, as in section 9. Its column weights are `eq` on the coordinates of pi
after the first `piRows`, filled with zeros, and its bit weights are `eq` on the key point's low 6 coordinates. Its
row point is the half, the key point's other coordinates, the point on l and the first `piRows` coordinates of pi. -/
def onC2 (lo : LinkOut R) : PcsClaim R :=
  ⟨.eq (resize (lo.kPi.drop p.piRows) (p.half + 1)), .eq (lo.kKey.take 6),
    [lo.kHalf] ++ lo.kKey.drop 6 ++ lo.kU ++ lo.kPi.take p.piRows, lo.kValue⟩

/-- A claim on `O3` as a claim of group 1. Its column weights are zero on the columns of `O2` and put the claim's weights
at the sent columns `kept`, filled with zeros to 2 times 2^half. The bit weights, row point and value stay. -/
def onC3 (x : C3Claim R) : PcsClaim R :=
  ⟨.table (resize (List.replicate (2 ^ p.half) [] ++ p.kept.map (x.wcol.getD · [])) (2 * 2 ^ p.half)),
    .table x.wbit, x.prow, x.value⟩

/-- The point in the stack of the claim on tables 8 and 9, as in section 10. The column part is ps then pj, filled with
zeros; the row part is row[0..4] then row[6..], filled with zeros; the selector is row[4..6]. The table coordinates
are lambda then the bits of `ty0` from bit 1. -/
def tablePoint (t : TableClaim R) : List (Lc R) :=
  resize (resize (t.col.drop p.logWords ++ t.col.take p.logWords) p.stack.mu ++ t.row.take 4 ++
    t.row.drop 6) (p.stack.mu + p.stack.m) ++ (t.row.drop 4).take 2 ++ [t.lambda] ++
    (bitForms O p.ty0 p.stack.lty).drop 1

/-- For wiring `k` (0 gamma, 1 beta, 2 alpha, 3 omega), whether the row and column points trade places in the stack. It
also gives the order in which the coordinates of the row part and the column part are taken. -/
def order (k : Nat) : Bool × List Nat × List Nat :=
  let slotCell := List.range' p.lc 4 ++ List.range p.lc
  match k with
  | 0 => (true, List.range p.lc, List.range (p.lmc + 5))
  | 1 => (false, slotCell, List.range' p.lm 3 ++ List.range p.lm ++ List.range' (p.lm + 3) (p.lv1 - (p.lm + 3)))
  | 2 => (false, slotCell, List.range (p.l3 + 1))
  | _ => (false, List.range 11, List.range 9)

/-- The point in the stack of the claim on wiring `k`, as in section 10. It reorders the points by `order`, takes the
column part filled with zeros, the row part R[0..4], a zero and R[6..] filled with zeros, and the selector R[4..6].
The table coordinates are the bits of `ty0 + 2 + k`. -/
def wirePoint (k : Nat) (w : Wire R) : List (Lc R) :=
  let o := order p k
  let r := o.2.1.map ((if o.1 then w.col else w.row).getD · [])
  let c := o.2.2.map ((if o.1 then w.row else w.col).getD · [])
  resize (resize c p.stack.mu ++ r.take 4 ++ [[]] ++ r.drop 6) (p.stack.mu + p.stack.m) ++
    (r.drop 4).take 2 ++ bitForms O (p.ty0 + 2 + k) p.stack.lty

/-- Holds when the table claim's column point has `logWords + 6` coordinates and its row point 20. It also requires four
wiring claims whose points have the lengths that `order` takes. -/
def pointsFit (t : TableClaim R) (ws : List (Wire R)) : Bool :=
  t.col.length == p.logWords + 6 && t.row.length == 20 && ws.length == 4 && ws.zipIdx.all fun x =>
    let o := order p x.2
    (if o.1 then x.1.col else x.1.row).length == o.2.1.length &&
      (if o.1 then x.1.row else x.1.col).length == o.2.2.length

/-- The claims on the stacked tables, each a point and a value. The claim on tables 8 and 9 comes first, then the wiring
claims in order. -/
def claimsOf (t : TableClaim R) (ws : List (Wire R)) : List (Claim R) :=
  (tablePoint O p t, t.value) :: ws.zipIdx.map fun x => (wirePoint O p x.2 x.1, x.1.value)

/-- What an inner verifier leaves before its claims are placed on the stack. `table`, `wires` and `message` are the claim
on tables 8 and 9, the four wiring claims and the optional claim on the message table. `com`, `clear` and `spare` hold
the commitment, the digest words and the prover's salt words, the caps fields hold the caps of `O1`, `O2` and `O3`,
`opened` the key table openings, and `rest` what the opening read. -/
structure Leaves (R G : Type) where
  table : TableClaim R
  wires : List (Wire R)
  message : Option (MessageClaim R)
  (com clear spare cap1 cap2 cap3 : List (Lc R))
  opened : List (Opn R)
  rest : G

/-- The inner verifier on one transcript. It runs the start, the ring check with the key table cap taken from `com`, the
sample of `O3`, the checks that the clear regions fit, sections 6 and 7, the links, and the Boolean half. It then runs
the opening on the caps and on the nine claims of group 1 (the samples of `O2` and `O3`, the link's claim on `O2`, and
the claims on `O3`), ends with a `Boundary`, and returns what is left. -/
def steps (lanes com bitmap digest sBits : List (Lc R)) (cnt : Lc R) (bs : List (Lc R)) :
    T R (Leaves R G) := do
  let s ← start O p lanes (statement O p com bitmap cnt digest)
  let f ← scopeT O (front O salt p (digestsOf (2 ^ p.capLog) (com.drop 1)))
  let o3 ← readOracle O p 1 p.cap3
  let items := sItems sBits ++ f.1
  lift (need (regionFits p (items.map (·.1)) && regionFits p (items.map (·.2))))
  let m ← machine O p Z (region p (items.map (·.1))) (region p (items.map (·.2))) bs sBits
  let l ← Z.pushLinks m.1.l s.2.1
  let c ← Z.boolean s.1 l.2 cnt fun _ ps pj => Z.linkEval l.1 (m.1.l.bit ++ m.1.l.word) ps pj
  let g ← scopeT O (Z.opening s.1.root c.main f.2.1.1 o3.1
    ([f.2.1.2, o3.2, onC2 p m.1] ++ m.2.c3.map (onC3 p)))
  boundary O
  pure ⟨c.table, m.2.wires ++ [m.1.omega], c.message, com, s.2.1, s.2.2, s.1.root, f.2.1.1, o3.1, f.2.2, g⟩

/-- Runs an inner verifier under the salt. It requires that `com` has 1 + 7 times 2^capLog words, that the bitmap has 2^n
/ 64 words, and that either the 27 message words or the 7 words of the message digest are given, with the other list
empty. It takes s by `counted`, opens the transcript with the tag `tag`, runs `steps`, checks the point lengths, and
returns what is left, the count, the bits of s and the last transcript state. -/
def run (lanes digest com bitmap : List (Lc R)) :
    M R (Leaves R G × Lc R × List (Lc R) × Tr R) := do
  need (com.length == 1 + 7 * 2 ^ p.capLog && bitmap.length == 2 ^ p.n / 64)
  need (lanes.length == 27 && digest.isEmpty || lanes.isEmpty && digest.length == 7)
  let c ← counted O p bitmap
  let t ← newConst O salt p.tag
  let r ← steps O salt p Z lanes com bitmap digest c.1 c.2.1 c.2.2 t
  need (pointsFit p r.1.table r.1.wires)
  pure (r.1, c.2.1, c.1, r.2)

/-- Runs `run` and returns its result with the claims on the stacked tables. It also returns the slot point, row point and
value of the claim on the message table, or empty ones if there is none. -/
def verify (lanes digest com bitmap : List (Lc R)) :
    M R (Left R (Leaves R G × Lc R × List (Lc R) × Tr R)) := do
  let r ← run O salt p Z lanes digest com bitmap
  let m := r.1.message.getD ⟨[], [], []⟩
  pure ⟨claimsOf O p r.1.table r.1.wires, m.slot, m.row, m.value, r⟩

end Top

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- The 27 words `words(M')` of the message, as variables of the statement. They are read from the statement words that
directly follow the bitmaps, from address `D.payload + 2 ^ D.height * D.words` onward. -/
def lanesOf (D : Dims) : List (Lc R) :=
  (List.range 27).map fun i => var O (stmt (D.payload + 2 ^ D.height * D.words + i))

end Aggregate.Iop.Fidelity
