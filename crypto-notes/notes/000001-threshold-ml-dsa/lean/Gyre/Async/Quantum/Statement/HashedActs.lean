import Gyre.Async.Statement.Model.Step
import Gyre.Async.Statement.Plan.Numbering
/-! # Acts that make or test roots and vector digests with a hash

In the game without digests, a root holds its leaves and its key hash, and the root of the totals holds the totals. A
stub holds its slice, and a proof of box M holds its vectors. This module replaces these with digests that a hash
gives. Each root is one number (rules D4 and D5, bytes A3). A leaf hashes the digest of its slice, and a stub holds
that digest. A proof holds one number for each vector (rule M2).

Nine acts change. Each changed act is the act of the game without digests with every flag off, except for the lines on
digests. A forward tests the first leaf of its position, where the game without digests looks for the first leaf that
passes. All other acts stay as in the game without digests, among them the help of rule D15 and the decoding of
relays. -/
namespace Gyre.Async.Hashed
open Gyre.Async Gyre.Async.Ctx
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

/-- The hash functions that give digests of leaves, lists, tree nodes and vectors. -/
structure Digs (P A : Type) where
  /-- Hashes the names and part of a leaf with the digest of its slice. At place 0 with the number 0, it gives the key hash. -/
  (leaf : Leaf P A → ℕ → ℕ)
  /-- Hashes the names of a leaf with its slice, or, at place n + 1, with a total. -/
  (list : Leaf P A → ℕ)
  /-- Hashes two child digests into the digest of their parent in a Merkle tree. -/
  (node : ℕ → ℕ → ℕ)
  /-- Hashes the vector of prover j for king k at a step, together with its salt. -/
  (vec : Sid P A → Step → ℕ → ℕ → List A × ℕ → ℕ)
/-- The data that an action names for its tests. -/
structure Way (A : Type) where
  /-- The path of leaf h of member l, which ends in a key hash. -/
  (leaf : ℕ → ℕ → List ℕ)
  /-- The total of member l. -/
  (total : ℕ → List A)
  /-- The path of the total of member l in the tree of the totals. -/
  (path : ℕ → List ℕ)
variable (D : Digs P A) (c : Ctx K A P) (F : Faults) (au : P → Signed P A → Bool) (x : Proc P A)
/-- The Merkle root of depth d over the digests `ds`. Zero digests fill the missing places. -/
def tree : ℕ → List ℕ → ℕ
  | 0, ds => ds.headD 0
  | d + 1, ds => D.node (tree d (ds.take (2 ^ d))) (tree d (ds.drop (2 ^ d)))
/-- The digests at all levels of the tree of depth d over `ds`. Each level lists the left subtree, then the right subtree,
then the root. -/
def levels : ℕ → List ℕ → List ℕ
  | 0, ds => [ds.headD 0]
  | d + 1, ds => levels d (ds.take (2 ^ d)) ++ levels d (ds.drop (2 ^ d)) ++ [tree D (d + 1) ds]
/-- The root that a path of sibling digests gives, starting from the digest v at place n and going up. -/
def climb (v n : ℕ) : List ℕ → ℕ
  | [] => v
  | w :: ws => climb (if n % 2 = 0 then D.node v w else D.node w v) (n / 2) ws
/-- The stub of a leaf (rule D7). It keeps the names and the part of the leaf and pairs the number of the dealing with the
digest of the slice. It drops the slice itself. -/
def stub (lf : Leaf P A) : Leaf P A := { lf with b := Nat.pair lf.b (D.list { lf with part := 0 }), frag := [] }
/-- The digest of the leaf behind a stub (rule D4). -/
def stubDig (z : Leaf P A) : ℕ := D.leaf { z with b := z.b.unpair.1 } z.b.unpair.2
/-- The digest of a leaf, computed through its stub. -/
def leafDig (lf : Leaf P A) : ℕ := stubDig D (stub D lf)
/-- A root in a header. It is a single entry with the names and the digest d, at a place above all positions. -/
def root (s : Sid P A) (b i l d : ℕ) : List (Leaf P A) := [⟨s, b, i, l, 130 + d, 0, []⟩]
/-- The root of member l. It hashes the tree root over the digests of all leaves but the last, together with the key hash
that the last leaf gives. -/
def rootOn (s : Sid P A) (b i l : ℕ) (lvs : List (Leaf P A)) : List (Leaf P A) :=
  root s b i l (D.node (tree D (Plan.lg s.m) (lvs.dropLast.map (leafDig D))) (lvs.getLast?.elim 0 (D.leaf · 0)))
/-- The digests of the totals. An entry toward position 0 gets the zero digest. -/
def totalDigs (zs : List (Leaf P A)) : List ℕ := zs.map fun z => if z.l = 0 then 0 else D.list z
/-- The name of the root of the totals. It is 129 plus the code of the list of members other than i whose items are empty,
a number above all positions. -/
def sumName (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) : ℕ :=
  129 + Encodable.encode (s.members.filter fun l => decide (l ≠ i ∧ c.itemVals s i prev N l = []))
/-- The totals of an honest dealer i under the weights W, one entry for each member. The entry for i itself, and for each
member with no items, is an empty total toward position 0. -/
def totals (W : ℕ → A →ₗ[K] A) (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) (keys : List (List A))
    (sh : Share A) : List (Leaf P A) := s.members.map fun l =>
  if l = i ∨ c.itemVals s i prev N l = [] then totLeaf s (prev.length + 1) i 0 [] else
    totLeaf s (prev.length + 1) i l (c.total W s prev (c.itemAt s i prev N l (c.mkItem s i prev N keys sh l)))
/-- The header of an honest dealer i (rules D5 and D6). It holds the following:
- the root of each other member, with empty entries for i and for positions outside the members;
- the root of the totals;
- the masked values;
- f + 1 values for each of the three forms and f + 1 values for the weighted total. -/
def header (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) (keys : List (List A)) (sh : Share A) : Header P A :=
  let ro := s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then rootOn D s (prev.length + 1) i l
    (c.mkRoot s i prev N l (keyOf keys l) (c.mkItem s i prev N keys sh l)) else []
  let W := c.colW s i prev N ro
  let roots := ro ++ [root s (prev.length + 1) i (sumName c s i prev N)
    (tree D (Plan.lg s.m) (totalDigs D (totals c W s i prev N keys sh)))]
  let ms := c.masked s i prev N roots (c.dealTot s i prev N keys sh)
  ⟨prev, N, roots, ms, ((List.range 3).map fun k => (List.range (s.f + 1)).map fun y =>
    (c.forms s i prev N roots ms k).ev fun v => c.dealPt s i prev N keys sh v y) ++
      [(List.range (s.f + 1)).map fun y =>
        weighted (c.coefW s i prev N roots) (c.total W s prev fun v => c.dealPt s i prev N keys sh v y)]⟩
variable (way : Way A)
/-- Rule D7: the total that the action names for member l lies under the root of the totals in the header. If l has no
items, the total must be f + 1 zeros. -/
def rooted (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) : Bool :=
  if c.itemVals s i H.prev H.N l = [] then decide (way.total l = List.replicate (s.f + 1) 0)
  else decide ((way.total l).length = s.f + 1 ∧ (way.path l).length = Plan.lg s.m ∧ H.roots.getD s.n [] =
    root s H.b i (sumName c s i H.prev H.N)
      (climb D (D.list (totLeaf s H.b i l (way.total l))) (s.members.idxOf l) (way.path l)))
/-- Rule D7: the score of the total of l plus the score of the total of the stream of key k equals Σ(l), the value at l of
the fourth shown polynomial of the header. -/
def scored (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (k : A) : Bool :=
  decide (c.score s i H (way.total l) + c.score s i H (c.total (c.weighs s i H) s H.prev fun v =>
    c.stream s H.b i l [k] (.point v)) = c.evalAt s.f (H.shown.getD 3 []) l)
/-- Rule D7: the path of leaf h of l ends in the key hash of key k, and `scored` holds for l and k. -/
def agree (s : Sid P A) (i : ℕ) (H : Header P A) (l h : ℕ) (k : A) : Bool :=
  decide ((way.leaf l h).getLast? = some (D.leaf (keyLeaf s H.b i l k) 0)) && scored c way s i H l k
/-- Rule D7: the test that member l runs on the deal of dealer i, given the key and item that l received. The test checks
the following:
- the total, its root and its score;
- the sizes of the key and item;
- root_l, which also covers the key hash;
- the values of the three forms at l;
- the product relation among the first values of the three shown polynomials. -/
def pass (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (key item : List A) : Bool :=
  (decide (way.total l = c.total (c.weighs s i H) s H.prev (c.itemAt s i H.prev H.N l item) ∧
    (H.shown.getD 3 []).length = s.f + 1) && rooted D c way s i H l && scored c way s i H l (key.headD 0)) &&
  decide (l ≠ i ∧ l ∈ s.members ∧ key.length = s.f + 1 ∧ item.length = (c.itemVals s i H.prev H.N l).length) &&
  nOk s i H.N && decide (rootOf H l = rootOn D s H.b i l (c.mkRoot s i H.prev H.N l key item)) &&
  (List.range 3).all (fun k => decide ((H.shown.getD k []).length = s.f + 1 ∧ c.evalAt s.f (H.shown.getD k []) l =
    (c.forms s i H.prev H.N H.roots H.masked k).ev (c.ptFrom s i H l key item))) &&
  decide ((H.shown.getD 0 []).headD 0 * (H.shown.getD 1 []).headD 0 = (H.shown.getD 2 []).headD 0)
/-- Rule D7: the stub z of member l is well formed, and its digest climbs its path to root_l from the place of z. -/
def leads (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (z : Leaf P A) : Bool :=
  decide (l ∈ s.members ∧ l ≠ i ∧ z.h ∈ s.members) &&
  decide (z.sid = s ∧ z.b.unpair.1 = H.b ∧ z.i = i ∧ z.l = l ∧ z.frag = []) &&
  decide ((way.leaf l z.h).length = Plan.lg s.m + 1 ∧
    rootOf H l = root s H.b i l (climb D (stubDig D z) (s.members.idxOf z.h) (way.leaf l z.h)))
/-- Rule D7: the leaf `lf` at place h is valid for member l. This holds when all of the following hold:
- its stub passes `leads`;
- its slice passes the slice test;
- the total of l is rooted;
- the weighted columns of the slice equal the total evaluated at h. -/
def valid (s : Sid P A) (i : ℕ) (H : Header P A) (l h : ℕ) (lf : Leaf P A) : Bool :=
  decide (lf.h = h) && leads D way s i H l (stub D lf) && c.sliceOk s i H l lf.frag && rooted D c way s i H l &&
  decide (weighCols (c.weighs s i H) lf.frag = evalCol (way.total l) h)
/-- The test of rule D14 on leaves or stubs. The header must be held, and `agree` must hold with the place and key of the
first leaf or stub. -/
def testHere (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (lvs : List (Leaf P A)) : Bool :=
  c.onHeld .none x s H && agree D c way s i H l ((lvs.map (·.h)).headD 0) ((c.keyFrom s lvs).headD 0)
/-- Rule D16: the help that position h sent for dealer i. If the leaf of h is valid and agrees, the function gives the
slice of the leaf plus the slice of the key's stream at r. Otherwise it gives nothing. -/
def helpFrom (s : Sid P A) (b i : ℕ) (H : Header P A) (r h : ℕ) : Option (List A) :=
  (x.frame s h (6, none, b, i)).bind fun
    | .help _ _ k lf => if valid D c way s i H h r lf && agree D c way s i H h r k then
        some (List.zipWith (· + ·) lf.frag (c.slice s H.prev (fun v => c.stream s H.b i h [k] (.point v)) r)) else none
    | _ => none
/-- The acts of box D with digests. A forward tests the first leaf of l in the answer. The acts not listed here are those
of the game without digests, with all flags off. -/
def dealing : DealAct P A → Option (Res P A)
  | .deal s b keys N => (c.live x s).bind fun y => (c.prevFor .none x s b).bind fun prev =>
    let H := header D c s y.1 prev N keys y.2
    if (x.dealtHd s b).isNone && decide (keys.length = s.n) && keys.all (fun g => decide (g.length = s.f + 1)) &&
        nOk s y.1 N && (decide (b = 1) || decide (b = 2) && x.has (.fellBack s) || decide (b = 3 ∧ c.circ.rows s prev ≠ 0)) then
      some { facts := [.dealt s keys H, .first s y.1 H, .good s y.1 H [] [],
          .pts s y.1 H ((c.layout s prev).map fun v => c.dealPt s y.1 prev N keys y.2 v y.1)] ++
        (s.members.filter fun l => decide (l ≠ y.1)).map fun l =>
          .made s l (.deal H (keyOf keys l) (c.mkItem s y.1 prev N keys y.2 l)) } else none
  | .good s i H => (c.live x s).bind fun y => (x.frame s i (1, none, H.b, 0)).bind fun
    | .deal H' key item => if decide (H = H' ∨ countedHere .none x s H.b i = some H) && (x.goodOn s i H).isNone &&
        c.onHeld .none x s H && pass D c way s i H y.1 key item then some { facts := c.goodFacts s i H y.1 key item } else none
    | _ => none
  | .answer s b h => (c.live x s).bind fun y => (x.dealtAt s b).bind fun (keys, H) => (x.frame s h (17, none, b, 0)).bind fun
    | .ask H' ls => if decide (H' = H ∧ y.1 ∉ ls ∧ ls.length ≤ s.m - s.t ∧ s.t ≤ goodCount .none au x s y.1 y.1 H) &&
        memberSet s ls && !x.madeTo s y.1 h (18, none, b, 0) then
      some { facts := [toPosition s y.1 h (.answer b (ls.filterMap fun l => (firstGood .none au x s l y.1 H).map (l, ·))
        ((ls.filter fun l => (firstGood .none au x s l y.1 H).isNone && decide (h ∈ s.members)).map fun l =>
          c.mkLeaf s y.1 H.prev H.N l (keyOf keys l) (c.mkItem s y.1 H.prev H.N keys y.2 l) h))] } else none
    | _ => none
  | .forward s b i l => (c.live x s).bind fun y => (x.firstHd s b i).bind fun H => (x.frame s i (18, none, b, 0)).bind fun
    | .answer _ _ lvs => ((lvs.find? fun lf => decide (lf.l = l)).filter (valid D c way s i H l y.1)).bind fun lf =>
      if x.madeTo s y.1 i (17, none, b, 0) && !x.madeTo s y.1 l (3, none, b, i) then
        some { facts := [toPosition s y.1 l (.forward i H lf)] } else none
    | _ => none
  | .rebuild s b i hs => (c.live x s).bind fun y => (countedHere .none x s b i).bind fun H => (s.party i).bind fun q =>
    let lvs := hs.filterMap fun h => (x.frame s h (3, none, b, i)).bind fun
      | .forward _ _ lf => if lf.h = h then some lf else none
      | _ => none
    if decide (y.1 ≠ i) && (x.ptsOn s i H).isNone && (c.prevFor .none x s b).isSome &&
        (placesOk .none s lvs && lvs.all fun lf => valid D c way s i H y.1 lf.h lf) &&
        !(s.members.any fun h => x.madeTo s y.1 h (5, none, b, i)) then
      if testHere D c x way s i H y.1 lvs then some { facts := [.keyed s i H ((c.keyFrom s lvs).headD 0),
        .pts s i H ((c.layout s H.prev).map (c.ptFrom s i H y.1 (c.keyFrom s lvs) (c.itemFrom s i H y.1 lvs)))] }
      else some { facts := .failed s b i q ::
        (s.members.filter fun h => decide (h ≠ i)).map fun h => toPosition s y.1 h (.complaint i b (lvs.map (stub D))) }
    else none
  | .confirm s b i l => (c.live x s).bind fun _ => (countedHere .none x s b i).bind fun H => (s.party i).bind fun q =>
    (complaintOf .none x s b i H l).bind fun zs =>
      if (c.prevFor .none x s b).isSome && !x.has (.failed s b i q) &&
          (placesOk .none s zs && zs.all (leads D way s i H l) && rooted D c way s i H l) &&
          !testHere D c x way s i H l zs then some { facts := [.failed s b i q] } else none
  | .relay s b i l hs => (c.live x s).bind fun y => (countedHere .none x s b i).bind fun H => (s.party i).bind fun q =>
    if x.has (.failed s b i q) && c.onHeld .none x s H && (complaintOf .none x s b i H l).isSome && memberSet s hs &&
        decide (hs.length = s.f + 1) && hs.all (fun h => (helpFrom D c x way s b i H y.1 h).isSome) &&
        !x.madeTo s y.1 l (23, none, b, i) then
      some { facts := [toPosition s y.1 l (.relay i b (c.atPosition s.f (c.cols s H.prev).length hs
        (fun h => (helpFrom D c x way s b i H y.1 h).getD []) l))] }
    else none
  | a => c.actDealing .none au x a
/-- Rules M1 and M2: after a fallback, a prover in box M sends its proof to all members. To each king it also sends the
vector for that king with its salt. The proof holds one digest for each vector. -/
def mulSend (s : Sid P A) (st : Step) (salts : List ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y => (c.gate .none x s st 2).bind fun pub =>
    let cols := c.colsOn .none s pub st y.1 (c.myPt x s); let ms := c.masksOn .none s pub st y.1 (c.myPt x s)
    let hs := s.positions.map fun k => (([] : List A), D.vec s st y.1 k (vecFor cols ms k, salts.getD (k - 1) 0))
    let ts := (List.range (s.f + 1)).map fun g =>
      ms.getD g 0 + weighted (c.weight s pub.deals st y.1 hs) (cols.map fun col => col.getD g 0)
    let pf : Proof P A :=
      ⟨none, hs, ts, c.mulMasked s (c.shapes .none s pub.deals) pub st y.1 hs ts (c.wires .none s pub (c.myPt x s))⟩
    if x.has (.fellBack s) && !x.provedIn s st 2 then
      some { facts := .used s st 2 pub :: .proved s st 2 y.1 pf ::
        if c.stepVals .none s pub st (c.myPt x s) = [] then (if (x.openedAt s st).isNone then [.opened s st []] else []) else
          toAll s y.1 (fun k => .mulVec st (vecFor cols ms k) (salts.getD (k - 1) 0)) ++ toAll s y.1 fun _ => .proof st pf }
    else none
/-- Rule M3: king k takes the vector of prover j, with j's standing proof, when three conditions hold. The vector has m +
1 entries, its digest matches the one in the proof, and its weighted part plus its last entry equals the value of the
proof's totals at k. -/
def takeVec (s : Sid P A) (st : Step) (k : ℕ) (ds : List (Stmts P A)) (m j : ℕ) : Option (Proof P A × List A) :=
  (x.frame s j (12, some st, 2, 0)).bind fun
    | .mulVec _ xs salt => (stands .none x s st 2 j).bind fun pf =>
      if decide (xs.length = m + 1) && decide (pf.hashes[k - 1]? = some ([], D.vec s st j k (xs, salt))) &&
        decide (weighted (c.weight s ds st j pf.hashes) xs.dropLast + xs.getLastD 0 = evalCol pf.ts k) then some (pf, xs) else none
    | _ => none
/-- The king's act in the second round of a multiplication at step `st` of session `s`, in the game where vectors travel
as digests. The member must be live in `s`. It also needs the public data of the multiplication with every flag off.
For each position `j` in `js`, the king takes the vector of `m + 1` values that `j` sent and records a `took` fact for it.
The act fires only under three conditions: the king has not acted for this step and round yet, `js` is a set of
positions of a committee of size `s.n`, and `js` has exactly `2 * s.f + 1` entries. It then records the `king` fact
and sends `fromKing st 2` to all members. For each of the `m` coordinates, that message carries the value at zero of
the Lagrange interpolation over `js`, with 0 for any missing value. In every other case the act returns `none`. -/
def mulKing (s : Sid P A) (st : Step) (js : List ℕ) (m : ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y => (c.mulOn .none x s st 2).bind fun pub =>
    (js.mapM fun j => (takeVec D c x s st y.1 pub.deals m j).map fun z => (j, z)).bind fun zs =>
      if !x.has (.king s st 2) && positionSet s.n js && decide (js.length = 2 * s.f + 1) then
        some { facts := .king s st 2 :: (zs.map fun z => .took s st z.1 y.1 pub.deals z.2.1 z.2.2) ++
          toAll s y.1 fun _ => .fromKing st 2 ((List.range m).map fun g =>
            c.I.interp js (fun h => ((zs.lookup h).map fun z => z.2.getD g 0).getD 0) 0) } else none
/-- One act of a process in the game where roots, leaves, stubs and proofs of box M hold digests. Dealing, `mulSend` and
`mulKing` are replaced by their versions with digests. Every other act is the act `c.act` of the base game. The flags
`F` reach only these unchanged acts. -/
def act : Local P A → Option (Res P A)
  | .deal a => dealing D c au x way a
  | .arith (.mulSend s st salts) => mulSend D c x s st salts
  | .arith (.mulKing s st js m) => mulKing D c x s st js m
  | b => c.act F au x b
/-- One step of the game where vectors travel as digests. A local act `b` of process `pid` runs only while `pid` is
running. It applies `act` with every flag off and with the authentication of the current state, and then adds the
result to the state of `pid`. Every other step is the step `c.step` of the base game with every flag off. -/
def step : Act P A → State P A → Option (State P A)
  | .loc pid b, σ => (σ.running pid).bind fun x => (act D c .none (c.auth σ) x way b).map (σ.add pid x)
  | a, σ => c.step .none a σ
end Gyre.Async.Hashed
