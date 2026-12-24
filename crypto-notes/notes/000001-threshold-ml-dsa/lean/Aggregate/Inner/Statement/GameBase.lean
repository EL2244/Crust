import Aggregate.Inner.Statement.FoldGame
import Aggregate.Inner.Statement.VerifierBase
import Aggregate.Inner.Statement.WalkGame
import Aggregate.Outer.Statement.OpeningByRuns
import Aggregate.Outer.Statement.Streams
/-! # The inner proof as a protocol of committed trees

This module writes the inner verifier, in the form with the ring digest (section 1 of specs/two-layer-variants.md, with 16
spare slots and key table rows of 202 + np words), as a protocol `innerQ` that commits its trees and reads their rows
by index. The opening of section 9 of specs/aggregate-inner-proof.md is `openingQ`. The module counts the protocol's
rounds and gives the shapes of its trees in order. It defines `Head` and `Reader`, which say how the extraction game
reads the statement and the messages of an inner proof, and the game `innerGame` built on them. It then states that
`innerQ` agrees with the inner proof's check, what its trees and rounds are,
and what bounds the game meets. -/
open Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Iop.MessageClaim

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.InnerGame

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fields (K E4)

variable {Row S : Type} [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4)

/-- Column `c` of a row `r` that holds only the sent columns `ids`, in rising order. It is word k of `r`, where k counts
the members of `ids` below `c`. -/
def column (ids : Finset ℕ) (r : Row) (c : ℕ) : K := wd r #{c' ∈ ids | c' < c}

/-- Element `j` of a row of an opening level. It is the element of E4 whose four limbs are words 4 j to 4 j + 3 of `r`,
lowest first, read by `e4`. -/
def element (r : Row) (j : ℕ) : E4 := e4 fun i => wd r (4 * j + i)

/-- Word `w` of half `π` of a row `r` of the key table, where `wd r i` is word i of `r`. Half 0 takes 276 + `np n` values
and starts at word 0. Half 1 takes 128 + `np n` values and starts at word (276 + `np n`) / 2, with two values to a
word, and a word past the half's values is zero. -/
noncomputable def half (n : ℕ) (π : Fin 2) (r : Row) (w : ℕ) : K :=
  if 2 * w < (if π = 0 then 276 else 128) + np n then
    wd r ((if π = 0 then 0 else (276 + np n) / 2) + w) else 0

/-- The index of the key table's row at position `x` = (k, y), as in section 3 of specs/aggregate-inner-proof.md. It is
((y >> rr) << (9 + rr)) | (k << rr) | (y mod 2^rr), with rr = 13 - `capLog`. -/
def index (capLog : ℕ) (x : ℕ × ℕ) : ℕ :=
  (x.2 >>> (13 - capLog)) <<< (9 + (13 - capLog)) ||| x.1 <<< (13 - capLog) ||| x.2 % 2 ^ (13 - capLog)

/-- The rows `c₀` are the committed rows of the key table in `Z`. For each position `x` in `positions`, each half `π` and
each word `w`, word `w` of half `π` of the row at `index Z.pins.capLog x` equals `leafItem` of `Z`'s key table at that
position. This follows section 3 of specs/aggregate-inner-proof.md. -/
def IsC0 (Z : Statement) (c₀ : ℕ → Row) : Prop :=
  ∀ x ∈ positions, ∀ π w, half wd Z.pins.n π (c₀ (index Z.pins.capLog x)) w =
    leafItem β Z.l Z.pins.n π x w

/-- A run of the opening whose query values come from opened rows. `h` holds the claim, `w` the weight, `code` the set's
code, and `a` and `b` the trees whose rows are read. `y` gives a query's value from its row in tree `a` and its row in
tree `b`; group 1 reads O2 and O3, and every other set names its one tree twice. -/
structure RunQ (Row : Type) where
  h : E4
  w : (ℕ → E4) → E4
  code : Open.Code
  (a b : ℕ)
  y : Row → Row → E4

/-- The run of the opening given by `R` once each query position `x` has the rows `ra x` and `rb x`. -/
def RunQ.on (R : RunQ Row) (ra rb : ℕ → Row) : Open.Run E4 :=
  ⟨R.h, R.w, fun x => R.y (ra x) (rb x), R.code⟩

/-- The run `R` with default rows. It serves the functions that read only its code. -/
def RunQ.bare (R : RunQ Row) : Open.Run E4 := R.on default default

/-- Reads the rows of `R`'s queries from trees `a` and `b`, then continues with the run on these rows. Query i of the set
sits at the position that its code gives for i and for the drawn value `fld (q₀ + i)`, so the set's queries are
numbered from `q₀`. Every other position gets the default row. -/
noncomputable def RunQ.opened (R : RunQ Row) (q₀ : ℕ) (fld : ℕ → ℕ) (k : Open.Run E4 → Iop Row S) :
    Iop Row S :=
  let xs : Fin R.code.queries → ℕ := fun i => R.code.pos i (fld (q₀ + i))
  let kept (rows : Fin R.code.queries → Row) (x : ℕ) : Row :=
    if h : ∃ i, xs i = x then rows h.choose else default
  .read R.a _ xs fun ra => .read R.b _ xs fun rb => k (R.on (kept ra) (kept rb))

/-- One boundary of the opening from its nonce on: the grinding with `g`, the index words and `gq`, then the rows of the
running set `R` and, if it joins here, of group 1's set `G`. It continues with `k` applied to the claim and weight
after the queries, and to `gq`. -/
noncomputable def queried (g : ℕ) (R : RunQ Row) (G : Option (RunQ Row)) (zj : E4)
    (k : E4 × ((ℕ → E4) → E4) → E4 → Iop Row S) : Iop Row S :=
  .after (queries g (count R.bare (G.map RunQ.bare)) fun fld gq => ret (fld, gq)) fun d =>
  R.opened 0 d.1 fun R' => match G.filter fun g => g.code.n = R.code.n with
    | none => k (afterQueries cm R' none zj d.1 d.2) d.2
    | some g => g.opened R.code.queries d.1 fun g' =>
        k (afterQueries cm R' (some g') zj d.1 d.2) d.2

/-- The levels of the opening from level `l` on, with level `l`'s table committed as tree 4 + `l` and with group 1's run
`G` joining under `zj` where its code has the size of the running set `R`. A level commits its table, draws `zd`,
reads `vd`, runs its queries and `fold` rounds, checks that their challenges are `Allowed`, and passes on a run on its
rows, with `G` dropped once it has joined. With no level left, it reads `fin`, runs the queries and the final rounds,
checks that the challenges are `Allowed`, that fin~(pt) is nonzero and that the weight times fin~(pt) equals the
claim, and ends with the claims `out`. -/
noncomputable def boundariesQ (pow : ℕ → ℕ) (out : S) :
    ℕ → List Open.Level → RunQ Row → Option (RunQ Row) → E4 → Iop Row S
  | l, [], R, G, zj =>
    let tot := total R.bare (G.map RunQ.bare)
    .send (ℕ → E4) fun fin => queried (pow l) R G zj fun s _ =>
    .after (Open.rounds 0 tot s.1 0 0 fun h pt _ => check (Allowed R.bare (G.map RunQ.bare) 0 pt ∧
      Open.ext tot fin pt ≠ 0 ∧ s.2 pt * Open.ext tot fin pt = h) (ret ())) fun _ => .done (some out)
  | l, lv :: rest, R, G, zj =>
    let tot := total R.bare (G.map RunQ.bare)
    let size := tot - lv.fold
    .commit (4 + l) Unit fun _ =>
    .after (draw E4 fun zd => send E4 fun vd => ret (zd, vd)) fun z =>
    queried (pow l) R G zj fun s gq =>
    .after (Open.rounds size lv.fold (s.1 + gq * z.2) 0 0 fun h pt zj' =>
      check (Allowed R.bare (G.map RunQ.bare) size pt) (ret (h, pt, zj'))) fun o =>
    boundariesQ pow out (l + 1) rest
      ⟨o.1, fun r => s.2 (Open.mix size r o.2.1) + oodTerm tot z.1 gq (Open.mix size r o.2.1), lv.code tot,
        4 + l, 4 + l, fun r _ => Open.ext lv.fold (element wd e4 r) (drop size o.2.1)⟩
      (if (joining R.bare (G.map RunQ.bare)).isSome then none else G) o.2.2

/-- The ring switch of a group whose rows lie in trees `a` and `b`, which draws `ch` and runs `kappa` column rounds on the
claim built from `sl`. It returns the run whose weight is `ringWeight` for the point `pr`, `pc`, and whose query value
is the sum over `ids` of eq at the challenges of these rounds times the column `f` of the two rows. It also returns
the extra value `x` of the rounds, which `openingQ` uses after group 0 to batch group 1's claims and after group 1 as
`zj` at level 0. -/
noncomputable def switchQ (c : Open.Code) (kappa : ℕ) (ids : Finset ℕ) (a b : ℕ)
    (f : Row → Row → ℕ → K) (pr pc : ℕ → E4) (sl : Fin 64 → E4) : Prot (RunQ Row × E4) :=
  draw (E4 × E4) fun ch => Open.rounds c.n kappa (ringClaim β ch sl) 0 0 fun h pt x =>
  ret (⟨h, fun r => ringWeight (c.n + kappa) ch (Open.mix c.n pr fun b => pc (b - c.n)) (Open.mix c.n r pt),
    c, a, b, fun ra rb => ∑ col ∈ ids, eqv kappa (drop c.n pt) col * algebraMap K E4 (f ra rb col)⟩,
    x)

/-- The opening of section 9 of specs/aggregate-inner-proof.md. It reads `sl₀`, checks it against the claim `c`, and
switches group 0 on O1 (tree 1). It then runs group 1's rounds on the nine claims `cs`, batched by powers of the value
that this switch returns, reads and checks `sl₁`, switches group 1 with columns `ids₂` from O2 (tree 2) and the other
columns from O3 (tree 3, sent columns `ids₃`), and runs the levels, ending with the claims `out`. -/
noncomputable def openingQ (P : Open.Pins) (ids₂ ids₃ : Finset ℕ) (c : PointClaim E4)
    (cs : Fin 9 → Claim E4) (out : S) : Iop Row S :=
  .after (send (Fin 64 → E4) fun sl₀ => check (∑ b : Fin 64, eqv 6 c.pbit b * sl₀ b = c.val) <|
    switchQ P.c₀ P.g₀.kappa P.ids₀ 1 1 (fun r _ => column wd P.ids₀ r) c.prow c.pcol sl₀) fun R =>
  .after (Open.rounds 0 (6 + P.g₁.kappa + P.g₁.logMsg) (∑ t : Fin 9, R.2 ^ (t : ℕ) * (cs t).val) 0 0
    fun h pt _ => send (Fin 64 → E4) fun sl₁ =>
    check (h = (∑ t : Fin 9, R.2 ^ (t : ℕ) * eqPt P.g₁.logMsg (cs t).prow (drop (6 + P.g₁.kappa) pt) *
      Open.ext P.g₁.kappa (cs t).wcol (drop 6 pt) * Open.ext 6 (cs t).wbit pt) *
        ∑ b : Fin 64, eqv 6 pt b * sl₁ b) <|
    switchQ P.c₁ P.g₁.kappa P.ids₁ 2 3
      (fun r₂ r₃ col => if col ∈ ids₂ then column wd ids₂ r₂ col else column wd ids₃ r₃ col)
      (drop (6 + P.g₁.kappa) pt) (drop 6 pt) sl₁) fun G =>
  boundariesQ wd e4 P.pow out 0 P.levels R.1 (some G.1) G.2

/-- Sample of section 4 of specs/aggregate-inner-proof.md, after the cap is read. It draws the point, reads the value and
returns the claim with extra column coordinate `o`, which is 0 for O2 and 1 for O3. -/
noncomputable def sampled (g : Inner.Group) (o : E4) : Prot (Claim E4) :=
  draw (Fin (g.logMsg + 6 + (g.kappa - 1)) → E4) fun p => send E4 fun v =>
  ret (sample g o (Inner.point p) v)

/-- The inner verifier for the statement `Z`, as a protocol that reads rows of committed trees by index, with the key
table as tree 0 and O1 as tree 1. It draws the point on O1 and reads its value, runs the first part of the ring check
(`frontA`), commits and samples O2, grinds, draws the queries, reads the `t` queried rows of the key table at their
positions under `index`, and runs the n + 6 rounds on keys. The halves of these rows are the `t` entries of `items`
from 5 n + 278 on, counted without the bits of s, and the protocol then commits and samples O3 and runs the arithmetic
table's check with the link, link 1, the Boolean half and the opening, which ends with the claims that leave. -/
noncomputable def innerQ (Z : Statement) : Iop Row (List (Leaving E4)) :=
  let n := Z.pins.n
  let t := Z.pins.t
  .after (draw (Fin (n + 13) → E4) fun p₁ => send E4 fun v₁ =>
    Z.parts.frontA.map fun t₀ => (Inner.point p₁, v₁, t₀)) fun a =>
  .commit 2 Unit fun _ => .after (sampled Z.pins.g₁ 0) fun s₂ =>
  .after (ground Z.pins.gReg ((Query t Z.pins.capLog → Fin (2 ^ 64)) × (Fin 9 → K)) ret) fun d =>
  let qs := queryList t Z.pins.capLog d.1
  .read 0 t (fun q => index Z.pins.capLog (qs.getD q 0)) fun rows =>
  .after ((roundsTree Z.pins.gRound 2 2 (n + 6) 0).bind fun s => send (Read K 2 2) fun fu =>
    ret fun π i => if h : 5 * n + 278 ≤ i ∧ i - (5 * n + 278) < t then half wd n π (rows ⟨_, h.2⟩)
      else packB β Z.l n t a.2.2 d.2 qs s fu π i) fun items =>
  .commit 3 Unit fun _ => .after (sampled Z.pins.g₁ 1) fun s₃ =>
  .after ((Z.parts.machine items).bind fun m => Z.parts.link1.bind fun l₁ =>
    (Z.parts.boolean m.link0 l₁ a.1 a.2.1).map fun o => (m, o)) fun o =>
  openingQ wd e4 (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ o.2.1
    (Parts.nine s₂ s₃ o.1) (o.2.2 :: List.ofFn o.1.wires)

/-- The count of rounds of Dense with `nr` row coordinates, a list of layer sizes and `np` position coordinates at the
start. Each layer takes nr + np + 1 rounds and adds its entry of the list to the position coordinates. -/
def denseRounds (nr : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: rest, np => nr + np + 1 + denseRounds nr rest (np + a)
/-- The count of rounds of Bottom with `nr` row coordinates and `w` word coordinates. It is w + 8 rounds, then two passes
over nr + w + 4 coordinates, then two more. -/
def botRounds (nr w : ℕ) : ℕ := w + 8 + 2 * (nr + w + 4) + 2

/-- The count of rounds of the arithmetic table's check and of the link, steps R0 to R7 of sections 6 and 7 of specs/aggregate-inner-proof.md. It follows from the dimensions held in `M`. -/
noncomputable def machineRounds (M : Rm K) : ℕ :=
  1 + (M.lr + 1) +
    (1 + denseRounds 6 (Trees.layers 5) 7 + 28 + denseRounds 10 (Trees.layers M.n) 6 +
      botRounds 10 (M.n + 2) + (M.n + 3)) +
    (denseRounds (M.lmc + 1) (Trees.layers 5) 0 + M.lc + 1) + (7 * (M.lc + 1) + 31 + (M.l3 + 2)) +
    (M.lv1 + 2) + (denseRounds M.lm (Trees.layers 7) (M.cut + 1) + botRounds M.lm (M.cut + 4) + 1) +
    M.n

/-- The round at which level 0 of the opening starts. It follows O1's sample and the front rounds, O3's sample, the
arithmetic table's check and link, link 1, the Boolean half, and the two groups' rounds of the opening. -/
noncomputable def firstBoundary (Z : Statement) : ℕ :=
  2 * Z.pins.n + 12 + 1 + machineRounds Z.M + 1 + (Z.pins.n + 56) +
    (1 + Z.pins.g₀.kappa) + (6 + Z.pins.g₁.kappa + Z.pins.g₁.logMsg) + (1 + Z.pins.g₁.kappa)

/-- The round at which boundary `l` of the opening starts. It is `firstBoundary` plus, for each earlier level, two rounds
and its `fold` rounds. -/
noncomputable def boundaryAt (Z : Statement) (l : ℕ) : ℕ :=
  firstBoundary Z + ((Z.pins.levels.take l).map fun lv => 2 + lv.fold).sum

/-- The count of rounds of the whole inner proof. It is the start of the last boundary, one more round, and that
boundary's final `tot` rounds. -/
noncomputable def innerRounds (Z : Statement) : ℕ :=
  boundaryAt Z Z.pins.levels.length + 1 + (Z.pins.bounds.getLast?.map Boundary.tot).getD 0

variable {T : Sorts} {U Y : Type}

/-- The labels of the inner hash for the trees. `regLeaf n` and `regNode n` label rows and nodes of the key table's tree
at size class n. `leaf` and `node` label rows and nodes of the proof's own trees, all at tag 1. -/
structure Labels (T : Sorts) where
  (regLeaf regNode : ℕ → T.Lab)
  (leaf node : T.Lab)

/-- The shape of a tree of the inner proof with code `c`, sent in round `round` at offset `first`, with rows of `len`
words. Its cap has 2^capb digests, where capb is the least of f0 + 1 and the depth, f0 being the largest family of
queries. Below the cap it climbs by steps of one bit. -/
def proofTree (b : Labels T) (round first : ℕ) (c : Inner.Code) (len : ℕ) : Shape T :=
  let capb := min (Nat.log 2 c.queries + 1) (c.logMsg + c.rate)
  ⟨round, first, capb, List.replicate (c.logMsg + c.rate - capb) 1, b.leaf, b.node, len⟩

/-- The trees of an inner proof in order. The key table's tree has rows of 202 + np words and spans 22 - `capLog` levels
below its cap in steps of two bits, with one step of one bit next to the cap if that count is odd. Then come O1, with
its cap after the key table's cap in message 0, O2, O3, and each level of the opening with rows of 4 * 2^fold words. -/
noncomputable def trees (b : Labels T) (Z : Statement) : List (Shape T) :=
  let P := Z.pins
  let top := 22 - P.capLog
  [⟨0, 0, P.capLog, List.replicate (top % 2) 1 ++ List.replicate (top / 2) 2, b.regLeaf P.n,
      b.regNode P.n, 202 + np P.n⟩,
    proofTree b 0 (2 ^ P.capLog) P.c₀ Z.ids₁.card, proofTree b (P.n + 4) 0 P.c₁ Z.M.ids₂.card,
    proofTree b (2 * P.n + 12) 0 P.c₁ Z.M.ids₃.card] ++
  (P.levels.zip (P.bounds.filterMap Boundary.next)).zipIdx.map fun x =>
    proofTree b (boundaryAt Z x.2) 0 x.1.2 (4 * 2 ^ x.1.1.fold)

/-- The shapes of the three size classes of the inner proof, each as a tuple (nu, `lr`, `le`, `lc`, length of `MC`, `lm`).
The values are those of section 1 of specs/aggregate-inner-proof.md: (8, 12, 12, 13, 10, 9), (10, 13, 13, 14, 12, 9)
and (12, 15, 15, 15, 13, 10). -/
def shapes : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(8, 12, 12, 13, 10, 9), (10, 13, 13, 14, 12, 9), (12, 15, 15, 15, 13, 10)]

/-- `Z` fits its size class, and its shape is one of the listed `shapes`. The shape is the tuple (n, lr, le, lc, size of
MC, lm) of section 1 of specs/aggregate-inner-proof.md. -/
def Pinned (Z : Statement) : Prop :=
  Z.Fits ∧ (Z.M.n, Z.M.lr, Z.M.le, Z.M.lc, Z.M.lmc, Z.M.lm) ∈ shapes

/-- What the statement of an inner proof fixes besides `com` and the message digest. `pins` holds the size class and its
parameters, and `M` holds the shape of the arithmetic table together with the bitmap and s. `ids₁` holds the sent
columns of `O1`, and `clear` holds the digest words. -/
structure Head where
  pins : Inner.Pins
  M : Rm K
  ids₁ : Finset ℕ
  clear : ℕ → ℕ → BitVec 64

/-- The statement that the head `h` gives on the message list `ρ` and the rows `R` of the key table. Offset i takes the
message that `MessageClaim.msgOf ρ` gives slot 16 + k, where k counts the set offsets of the bitmap below i. The
digest words come from `h.clear`, and the words of the message table from `ρ`. -/
def Head.on (h : Head) (ρ : MsgList) (R : ℕ → ℕ → ℕ → ℕ → ℤ) : Statement :=
  ⟨h.pins, h.M, h.ids₁,
    ⟨R, h.M.bm, fun i => msgOf ρ (16 + #{j ∈ h.M.bm | j < i}), h.clear⟩, MessageClaim.word ρ⟩

/-- This structure says how the game reads an inner proof: `head` parses the statement of a start or gives none, `dg`
gives its message digest, and `labels` names the hash labels of the trees. `q` gives the protocol for a start and a
message list, `items` the items of a prover's message, `stream` the stream of a hash value, and `caps` the digests of
the caps in a message. `e4` reads four words as an element of E4, and `fill` is the filler input of the hash. -/
structure Reader (T : Sorts) (U Y : Type) where
  head : Start T → Option Head
  dg : Start T → T.Dig
  labels : Labels T
  q : Start T → List T.Txt → FlatQ U Y T.Ws (List (Leaving E4))
  items : T.Msg → ℕ → U
  stream : T.Val → Y
  caps : Start T → ℕ → T.Msg → List T.Dig
  e4 : (Fin 4 → K) → E4
  fill : T.Ws

variable (L : Reader T U Y) (F : FoldGame.Reader T E4)

/-- Word `i` of the input of one call of the inner hash, as an element of K. It is zero past the end of the input. -/
noncomputable def wordOfCell (ws : T.Ws) (i : ℕ) : K := Fields.word ((F.words ws).getD i 0).toNat

/-- This is how the game reads an inner proof: it admits a start that has a head, and takes from that head the bitmap's
weight, the room 2^n - 16, the count of rounds and the trees, with digests of 7 words. An output is `good` if all its
claims hold, and rows `c₀` are `derived` if they are the key table of some key rows `R`. For a message list `ρ` and
every `R` whose key table is `c₀`, `found` asks that the list decoded from the rows `c₁` of O1 hold a table good for
the statement on `ρ` and `R`, and `holds` asks for some such table on the sent columns of O1. -/
noncomputable def reading : Reading T U Y (List (Leaving E4)) where
  admits st := L.head st ≠ none
  weight st := (L.head st).elim 0 fun h => h.M.bm.card
  room st := (L.head st).elim 0 fun h => 2 ^ h.pins.n - 16
  rounds st := (L.head st).elim 0 fun h => innerRounds (h.on [] 0)
  dg := L.dg
  trees st := (L.head st).elim [] fun h => trees L.labels (h.on [] 0)
  q := L.q
  items := L.items
  stream := L.stream
  caps := L.caps
  good st out := ∀ h ∈ L.head st, ∀ c ∈ out, c.Holds (h.on [] 0).data
  derived st c₀ := ∀ h ∈ L.head st, ∃ R, IsC0 (wordOfCell F) (h.on [] R) c₀
  found st c₀ c₁ ρ := ∀ h ∈ L.head st, ∀ R, let Z := h.on (ρ.map F.bytes) R
    IsC0 (wordOfCell F) Z c₀ →
      ∃ a ∈ Z.list fun x => column (wordOfCell F) h.ids₁ (c₁ x), Z.l.Good (Z.slotsOf a)
  holds st c₀ ρ := ∀ h ∈ L.head st, ∀ R, let Z := h.on (ρ.map F.bytes) R
    IsC0 (wordOfCell F) Z c₀ → ∃ a, On h.pins.g₀ h.ids₁ a ∧ Z.l.Good (Z.slotsOf a)
  fill := L.fill
  hw := 7

/-- The counts of the game, from the table of counts with 41243424 as the largest count of positions. -/
def nums : Nums := FoldGame.tableOne 41243424

/-- This is the game that `reading L F` builds over the base game `G`, at the parameter `nums.κ`. The inner proofs are
those of `reading L F`, and `G` supplies the hash values, the codes of message lists and the tree nodes. -/
noncomputable def innerGame (G : Game T) : Game T := (reading L F).game nums.κ G

/-- These are the conditions on a reader of inner proofs. No label of a row or node of a tree equals the label `G.msgLab`
of message lists. For each start with a head `h`, the tag differs from the fold's, the statement `h.on [] 0` is
`Pinned`, and for each message list `ρ` of at most 2^n - 16 messages the words of `G.code ρ` are the code of its
messages. The data `h.M`, which hold the shape of the size class and the bitmap, meet `Means` on each statement `h.on
ρ R` that is `Counted`. For each such start and each message list, `L.q` is fair and runs `innerQ` on that list with
zero in place of the key rows. -/
def Reader.Ok [Inhabited T.Ws] [Fintype Y] [Nonempty Y] (G : Game T) : Prop :=
  (∀ n, L.labels.regLeaf n ≠ G.msgLab ∧ L.labels.regNode n ≠ G.msgLab) ∧
  L.labels.leaf ≠ G.msgLab ∧ L.labels.node ≠ G.msgLab ∧
  ∀ st, ∀ h ∈ L.head st, st.tag ≠ F.tag ∧ Pinned (h.on [] 0) ∧
    (∀ ρ : List T.Txt, ρ.length ≤ 2 ^ h.pins.n - 16 →
      F.words (G.code ρ) = code (ρ.map F.bytes)) ∧
    (∀ ρ R, (h.on ρ R).Counted → h.M.Means (h.on ρ R).l h.pins.t) ∧
    ∀ ρ, (L.q st ρ).Fair ∧
      (L.q st ρ).iop = innerQ (wordOfCell F) L.e4 (h.on (ρ.map F.bytes) 0)

/-- Take a `Pinned` statement on a message list `ρ` and key rows `R`, and trees `ws` whose tree 0 is the key table of `R`.
Let `p` be the protocol tree of the verifier that takes oracles as whole words, with O1 read from tree 1, and let `p'`
be the protocol tree of `innerQ` on `ws`, run with zero in place of `R`. If `p` is `Doomed` at `κ` for `good`, then so
is `p'`. The converse holds if the first 128 words of a row can take any values and `e4` is surjective. -/
def InnerTreeStmt : Prop :=
  ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4) (h : Head)
    (ρ : MsgList) (R : ℕ → ℕ → ℕ → ℕ → ℤ) (ws : ℕ → ℕ → Row) (κ : ENNReal)
    (good : List (Leaving E4) → Prop), Pinned (h.on ρ R) → IsC0 wd (h.on ρ R) (ws 0) →
    let p := (h.on ρ R).parts.tree fun x => column wd h.ids₁ (ws 1 x)
    let p' := (innerQ wd e4 (h.on ρ 0)).tree ws
    (Doomed κ good p → Doomed κ good p') ∧
    ((∀ f : ℕ → K, ∃ r, ∀ i < 128, wd r i = f i) → Function.Surjective e4 →
      Doomed κ good p' → Doomed κ good p)

/-- For each `Z` that is `Pinned`, `innerQ` commits its trees in order and in the rounds that `trees` gives. Every run of
its tree has `innerRounds Z` rounds, and a fair flat reading of it exists on a stream of 118 words. The tuple of n,
the round count, the entries at round 0 and the total places of the trees is (8, 766, 144, 8475408), (10, 834, 160,
13456160) or (12, 911, 160, 41243424). Every later round has at most 128 entries. Also, `nums.n0 ^ 100` lies above
2^2529 and at most 2^2530. -/
def InnerShapeStmt : Prop :=
  (∀ (T : Sorts) (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4)
    (b : Labels T) (Z : Statement), Pinned Z →
    (innerQ wd e4 Z).Ordered 2 ∧ Timed (trees b Z) (innerQ wd e4 Z) 0 ∧
    (∀ ws, Rounds ((innerQ wd e4 Z).tree ws) (innerRounds Z)) ∧
    (∀ (U : Type), ∃ q : FlatQ U (Fin 118 → Word) Row _, q.Fair ∧ q.iop = innerQ wd e4 Z) ∧
    (Z.pins.n, innerRounds Z, entries (trees b Z) 0,
      ((trees b Z).map fun t => places t.capLog t.steps).sum) ∈
      [(8, 766, 144, 8475408), (10, 834, 160, 13456160), (12, 911, 160, 41243424)] ∧
    ∀ r ≠ 0, entries (trees b Z) r ≤ 128) ∧
  2 ^ 2529 < nums.n0 ^ 100 ∧ nums.n0 ^ 100 ≤ 2 ^ 2530

/-- The game `innerGame L F G` meets `Rules` at the numbers `nums`. The hypotheses are `Uniform G L.stream nums` on the
hash values, that `F.bytes` is injective with messages of at most 207 bytes, and that the reader meets `Reader.Ok`. -/
def InnerRulesStmt : Prop :=
  ∀ (T : Sorts) (U Y : Type) [Inhabited T.Ws] [Fintype T.Val] [Fintype Y] [Nonempty Y]
    (L : Reader T U Y) (F : FoldGame.Reader T E4) (G : Game T), Uniform G L.stream nums →
    (Function.Injective F.bytes ∧ ∀ t, (F.bytes t).length ≤ 207) → L.Ok F G →
    Rules (innerGame L F G) nums

/-- Assume `Uniform G L.stream nums`, `L.Ok F G` and `F.Ok G nums`, and let `g` be the game of inner proofs and the fold
of claims together. Then `g` meets `Rules` at `nums`. Take any `luck` that gives the error charged to a call as
`Charges g luck` asks, any program `P` within the caps `q`, `d`, `n`, and any start state `ψ` of mass 1. For all
positive `a` and `e`, the event `FoldGame.Miss` has chance at most the square of `yBound nums q d n (P.lucky ψ luck) a
e`. At q = 0 it has chance at most `P.lucky ψ luck` + 161 n^2 / 2^449. -/
def InnerEndStmt : Prop :=
  ∀ (T : Sorts) (U Y Mem : Type) [Inhabited T.Ws] [Fintype (Cell T)] [Fintype T.Val] [Fintype Y]
    [Nonempty Y] [AddCommGroup T.Val] [Fintype Mem] (L : Reader T U Y) (F : FoldGame.Reader T E4)
    (G : Game T), Uniform G L.stream nums → L.Ok F G → F.Ok G nums →
    let g := FoldGame.foldGame F (innerGame L F G)
    Rules g nums ∧ ∀ (k : ℕ) (luck : Compressed.DB (Cell T) T.Val → Cell T → ℚ) (P : Prog (Cell T) T.Val Mem k)
      (ψ : Reg (Cell T) T.Val Mem k → ℂ) (q d n : ℕ), Charges g luck → P.Caps q d n → mass ψ = 1 →
      (∀ a e : ℝ, 0 < a → 0 < e → P.prob ψ (FoldGame.Miss F (innerGame L F G)) ≤
        yBound nums q d n (P.lucky ψ luck) a e ^ 2) ∧
      (q = 0 → P.prob ψ (FoldGame.Miss F (innerGame L F G)) ≤
        P.lucky ψ luck + 161 * n ^ 2 / 2 ^ 449)

end Aggregate.Iop.InnerGame
