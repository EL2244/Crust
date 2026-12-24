import Aggregate.Circuit.Statement.Fidelity.InnerVerifier
/-! # The inner verifier for unregistered keys, as rows of the outer circuit

This module defines the rows that the outer circuit makes when it runs the inner verifier of the form for unregistered
keys (sections 5 and 6 of specs/unregistered-keys.md). It spells out the bits of the count s, the ring check, the order
of the steps and the points of the six claims that leave. The steps of the arithmetic table, the link, the links on
O1, the Boolean half and the opening enter as the fields of `Parts`. A name declared in the namespace `Any` replaces
the same name of the form for registered keys, and every other name keeps its meaning from that form. -/

namespace Aggregate.Iop.Fidelity.Top.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths

/-- The claims on bases that the link passes to step R5 of the arithmetic table. The parent `Top.GClaims` holds the claims
on the bases of the blocks WE and WK. The field `ga` adds the point ap and the value Ua of the claim on the bases of
the block WA. -/
structure GClaims (R : Type) extends Top.GClaims R where
  ga : List (Lc R) × Lc R

/-- The output of the link: that of the form for registered keys, `Top.LinkOut`, and three more fields. The field `a` is
the claim VA on the bits of lane 31. The fields `gaPt` and `gaValue` are the point ap and the value Ua of the claim on
the bases of WA. -/
structure LinkOut (R : Type) extends Top.LinkOut R where
  a : BitClaim R
  gaPt : List (Lc R)
  gaValue : Lc R

/-- The claims that the Boolean half leaves after its closing rounds. The field `main` is the claim on the slot oracle O1,
which the opening settles. The fields `sig` and `block` are the claims on the tables of the signature circuit and of
the block circuit. -/
structure Closed (R : Type) where
  main : PcsClaim R
  (sig block : TableClaim R)

/-- The steps of the inner verifier that this module takes as parameters. For the arithmetic table, `draw` gives the
challenges of R0, `r1` runs R1, `link` runs the link, and `rows` runs the remaining steps on the CLEAR regions of both
halves. After these, `pushLinks` gives data of type `P`, the four links on O1 and the point and value of the record
table; `linkEval` evaluates a link's weight from that data; `boolean` runs the Boolean half to the end of its closing
rounds; and `opening` opens the claim on O1 and the seven claims on O2 and O3 against their caps and returns what it
read and hashed as a value of type `G`. -/
structure Parts (R P G : Type) where
  draw : T R (Chal R)
  r1 : Chal R → T R (B2 R)
  link : (xi : List (Lc R)) → (ll nl : Lc R) → T R (LinkOut R)
  rows : Chal R → B2 R → GClaims R → (clear0 clear1 : List (Lc R)) → T R (RowsOut R)
  pushLinks : (l a : BitClaim R) → (clearWords : List (Lc R)) → T R (P × List (Link R) × MessageClaim R)
  linkEval : P → Nat → (ps pj : List (Lc R)) → M R (Lc R)
  boolean : Session R → List (Link R) → (count : Lc R) →
    (linkEval : Nat → (ps pj : List (Lc R)) → M R (Lc R)) → T R (Closed R)
  opening : (cap1 : List (Lc R)) → PcsClaim R → (cap2 cap3 : List (Lc R)) → List (PcsClaim R) → T R G

variable {R : Type} [Add R] [Mul R] (O : Ops R) (salt ts : Nat → Lc R) (p : Pins)

/-- The ring check up to the draw of phi. It checks a nonce and draws wr and tf, then reads quot, each of the `p.n` slot
rounds and the eleven values A_0 to A_10 in both halves, each time followed by a nonce and a draw. It returns the
clear items of both halves in order, without those of the bits of s. -/
def frontA : T R (Both R) := do
  grind O p.gW
  let w ← drawn O
  let tf ← eachT O (List.range p.n) fun _ => drawn O
  let mq ← readDraw O 256 256 p.gR
  let rs ← eachT O (List.range p.n) fun _ => readDraw O 3 2 p.gSlot
  let v ← readDraw O 11 11 p.gPhi
  pure (w ++ tf.flatten ++ mq ++ rs.flatten ++ v)

/-- The whole ring check: `frontA`, the cap and sample of O2, the draws of the queries, the openings of the pair table
against `cap` under `salt`, and the closing rounds of `registry`. It returns the clear items of both halves that
follow those of s, the cap and sample claim of O2, and the openings. -/
def front (cap : List (List (Lc R))) :
    T R (Both R × (List (Lc R) × PcsClaim R) × List (Opn R)) := do
  let a ← frontA O p
  let o ← readOracle O p 0 p.cap2
  let q ← queryDraws O p
  let rows ← lift (openings O salt p cap q.1)
  let r ← registry O p
  pure (a ++ q.2 ++ rows.map (fun x => halvesOf p x.row) ++ r, o, rows)

/-- Takes `p.n + 1` hinted words as the bits of the count s, lowest bit first. Its rows require each word to be 0 or 1 and
the sum of 2^i times word i to equal the word `cnt`. It returns the bits. -/
def counted (cnt : Lc R) : M R (List (Lc R)) := scope O do
  let b ← seq (fun _ => hintK O) (List.range (p.n + 1))
  allBits O b
  let t ← combK O b ((List.range (p.n + 1)).map (2 ^ ·))
  eqK O t cnt
  pure b

variable {P G : Type} (Z : Parts R P G)

/-- The check of the arithmetic table with the link: the nonce and draws of R0, then R1, the link and the remaining steps.
The link takes the first 12 coordinates of R1's point, its coordinates from `p.lr` on, and the values LL0 and NL0. The
link's three claims on bases pass to `Z.rows`, along with the CLEAR regions `clear0` and `clear1`. -/
def machine (clear0 clear1 : List (Lc R)) : T R (LinkOut R × RowsOut R) := do
  grind O p.gR0
  let ch ← Z.draw
  let b ← scopeT O (Z.r1 ch)
  let lo ← scopeT O (Z.link (b.pt.take 12 ++ b.pt.drop p.lr) b.ll b.nl)
  let out ← scopeT O (Z.rows ch b ⟨⟨(lo.gPt, lo.gValue), (lo.gkPt, lo.gkValue)⟩, (lo.gaPt, lo.gaValue)⟩ clear0 clear1)
  pure (lo, out)

/-- The point in the stack of tables for a claim on a slot circuit's tables. The column part is the coordinates of `t.col`
from 14 on and then its first 14, the row part is `t.row` without coordinates 4 and 5, each part is filled with zeros,
and the selector is coordinates 4 and 5. The table coordinates are `t.lambda` and then the bits of `p.ty0` above the
lowest. -/
def tablePoint (t : TableClaim R) : List (Lc R) :=
  resize (resize (t.col.drop 14 ++ t.col.take 14) p.stack.mu ++ t.row.take 4 ++
    t.row.drop 6) (p.stack.mu + p.stack.m) ++ (t.row.drop 4).take 2 ++ [t.lambda] ++
    (bitForms O p.ty0 p.stack.lty).drop 1

/-- For claim `k` among gamma, beta, alpha and omega, it says whether the row and column points trade places and lists the
coordinates that form R and C. For `k < 3` it is the order of the form for registered keys. Otherwise nothing trades
places, and R and C are 12 row and 10 column coordinates in rising order. -/
def order (k : Nat) : Bool × List Nat × List Nat :=
  if k < 3 then Top.order p k else (false, List.range 12, List.range 10)

/-- The point in the stack of tables for claim `k` among gamma, beta, alpha and omega, with R and C picked by `order`. The
column part is C, the row part is R[0..4], a zero and R[6..], each part is filled with zeros, and the selector is
R[4..6]. The table coordinates are the bits of `p.ty0 + 2 + k`. -/
def wirePoint (k : Nat) (w : Wire R) : List (Lc R) :=
  let o := order p k
  let r := o.2.1.map ((if o.1 then w.col else w.row).getD · [])
  let c := o.2.2.map ((if o.1 then w.row else w.col).getD · [])
  resize (resize c p.stack.mu ++ r.take 4 ++ [[]] ++ r.drop 6) (p.stack.mu + p.stack.m) ++
    (r.drop 4).take 2 ++ bitForms O (p.ty0 + 2 + k) p.stack.lty

/-- Tests the lengths of the points of the six claims that leave. The claims `s` and `b` each have 20 column and 20 row
coordinates. The list `ws` has four claims, each with the lengths that `order` lists. -/
def pointsFit (s b : TableClaim R) (ws : List (Wire R)) : Bool :=
  s.col.length == 20 && s.row.length == 20 && b.col.length == 20 && b.row.length == 20 &&
    ws.length == 4 && ws.zipIdx.all fun x =>
    let o := order p x.2
    (if o.1 then x.1.col else x.1.row).length == o.2.1.length &&
      (if o.1 then x.1.row else x.1.col).length == o.2.2.length

/-- The claims that leave, as pairs of a point in the stack and a value. The claim on the signature circuit's tables comes
first, then that on the block circuit's tables, then those of `ws` in order. -/
def claimsOf (s b : TableClaim R) (ws : List (Wire R)) : List (Claim R) :=
  (tablePoint O p s, s.value) :: (tablePoint O p b, b.value) ::
    ws.zipIdx.map fun x => (wirePoint O p x.2 x.1, x.1.value)

/-- What the inner verifier leaves before its claims are placed in the stack of tables. `sig` and `block` are the claims
on the tables of the signature circuit and of the block circuit, `wires` holds those on gamma, beta, alpha and omega,
and `pub` is the point and value of the record table. `com` is the commitment to the pair table, `clear` the digest
words, `spare` the further words that `start` returns, `cap1`, `cap2`, `cap3` the caps of O1, O2, O3, `opened` the
openings of the pair table, and `rest` what the opening returns. -/
structure Leaves (R G : Type) where
  (sig block : TableClaim R)
  wires : List (Wire R)
  pub : MessageClaim R
  (com clear spare cap1 cap2 cap3 : List (Lc R))
  opened : List (Opn R)
  rest : G

/-- All steps of the inner verifier on one transcript: the start, the ring check, the sample of O3, the arithmetic table
with the link, the links on O1, the Boolean half, the opening and a last `boundary`. The start absorbs `com`, the
count `cnt` and the list's md, given as `digest`, with no bitmap and no message words. The rows of the pair table are
opened under that table's salt `ts`, and the definition fails unless the clear items of both halves pass `regionFits`. -/
def steps (com digest sBits : List (Lc R)) (cnt : Lc R) : T R (Leaves R G) := do
  let s ← start O p [] (statement O p com [] cnt digest)
  let f ← scopeT O (front O ts p (digestsOf (2 ^ p.capLog) (com.drop 1)))
  let o3 ← readOracle O p 1 p.cap3
  let items := sItems sBits ++ f.1
  lift (need (regionFits p (items.map (·.1)) && regionFits p (items.map (·.2))))
  let m ← machine O p Z (region p (items.map (·.1))) (region p (items.map (·.2)))
  let l ← Z.pushLinks m.1.l m.1.a s.2.1
  let c ← Z.boolean s.1 l.2.1 cnt (Z.linkEval l.1)
  let g ← scopeT O (Z.opening s.1.root c.main f.2.1.1 o3.1
    ([f.2.1.2, o3.2, onC2 p m.1.toLinkOut] ++ m.2.c3.map (onC3 p)))
  boundary O
  pure ⟨c.sig, c.block, m.2.wires ++ [m.1.omega], l.2.2, com, s.2.1, s.2.2, s.1.root, f.2.1.1, o3.1, f.2.2, g⟩

/-- The inner verifier in the circuit: it takes the bits of `cnt`, starts the transcript under `salt` with tag `p.tag`,
and runs `steps`. It fails unless `digest` has 7 words, `com` has 1 + 7 * 2^`p.capLog` words and the claims pass
`pointsFit`. It returns the `Leaves`, the bits of s and the last state of the transcript. -/
def run (digest com : List (Lc R)) (cnt : Lc R) : M R (Leaves R G × List (Lc R) × Tr R) := do
  need (digest.length == 7 && com.length == 1 + 7 * 2 ^ p.capLog)
  let b ← counted O p cnt
  let t ← newConst O salt p.tag
  let r ← steps O ts p Z com digest b cnt t
  need (pointsFit p r.1.sig r.1.block r.1.wires)
  pure (r.1, b, r.2)

/-- Runs `run` and returns its result in the form that the outer circuit takes. The result holds the claims of `claimsOf`,
the fields `slot`, `row` and `value` of the record table's evaluation `pub`, and the full output of `run`. -/
def verify (digest com : List (Lc R)) (cnt : Lc R) : M R (Left R (Leaves R G × List (Lc R) × Tr R)) := do
  let r ← run O salt ts p Z digest com cnt
  pure ⟨claimsOf O p r.1.sig r.1.block r.1.wires, r.1.pub.slot, r.1.pub.row, r.1.pub.value, r⟩

end Aggregate.Iop.Fidelity.Top.Any
