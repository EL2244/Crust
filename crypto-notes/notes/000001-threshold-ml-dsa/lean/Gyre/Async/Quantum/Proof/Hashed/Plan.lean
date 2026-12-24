import Gyre.Async.Proof.Digests.Alg
import Gyre.Async.Proof.Digests.Plan
import Gyre.Async.Proof.Digests.Vals
import Gyre.Async.Proof.Signing.ActsDeal
import Gyre.Async.Quantum.Proof.Hashed.Open
import Gyre.Async.Quantum.Proof.Rule.LinkPlan
import Gyre.Async.Quantum.Statement.Hashed
import Gyre.Async.Witness.Keys.SignVal
/-! # Gyre with real digests: what an action hashes, the opening that a record gives, and the run as one with ideal digests

This module lists, for each action and message, the hash inputs that it reads and the order in which it reads them. It
builds the handler that runs the game under a hash function. From the record of a run, it defines the opening of
roots, stubs and vectors, and the way back that closes them again. A `Scene` fixes the tables and a list of actions
with their paths. From its record the module derives the setup `q` and the tables `t` of the game with digests, and
the state of that game that stands for a state of the run. -/
open Gyre.Async.Digests Gyre.Async.Game
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Common.Fq L] (p : Game.Setup L) (u : Public) (H : Common.Bytes → Common.Out)
  (h : In (V L) → Ans L) (τ : Place (V L) → V L) (ς : SaltName (V L) → ℕ) (π : PadName L → V L)

/-- The chain of calls that takes in a list two values at a time. Each call takes the previous digest, the counter `k` and
the next pair, and the chain goes on from its answer with counter `k + 1`. It drops a trailing odd value. -/
def linkPts (y : Ans L) (k : ℕ) : List (V L) → List (In (V L))
  | a :: b :: v => .next y.1 k [a, b] :: linkPts (h (.next y.1 k [a, b])) (k + 1) v
  | _ => []
/-- The dealer's chain for the header `Hd`. Call 0 is the DEAL input with the first `s.n` roots and no masked or shown
values. The next call takes the remaining roots as totals. The chain then takes in the first 58 masked values from
counter 2. -/
def ptsD (s : Sd L) (i : ℕ) (Hd : Header ℕ (V L)) : List (In (V L)) :=
  let x := In.deal s i { Hd with roots := Hd.roots.take s.n, masked := [], shown := [] }
  let x' := In.totals (h x).1 (Hd.roots.drop s.n); x :: x' :: linkPts h (h x') 2 (Hd.masked.take 58)
/-- The chain of a check proof, empty if the proof has no digest. It runs the kings input, then the check input on the
deal, the kings' digest and `pf.ts`, then the first 58 masked values from counter 1. -/
def ptsK (s : Sd L) (st : Step) (j : ℕ) (pf : Proof ℕ (V L)) : List (In (V L)) := pf.dg.elim [] fun dg =>
  let x := In.check s st j dg.deal (h (.kings dg)).1 pf.ts; .kings dg :: x :: linkPts h (h x) 1 (pf.masked.take 58)
/-- The chain of a multiplication proof. It runs the prove input on the statements `ds` and the proof's hashes, then the
input with counter 1 on `pf.ts`, then the first 58 masked values from counter 2. -/
def ptsM (s : Sd L) (ds : List (Stmts ℕ (V L))) (st : Step) (j : ℕ) (pf : Proof ℕ (V L)) : List (In (V L)) :=
  let x := In.prove s ds st j pf.hashes; let x' := In.next (h x).1 1 pf.ts; x :: x' :: linkPts h (h x') 2 (pf.masked.take 58)
/-- The node inputs of a binary tree of depth `d` over the digests `ds`, in post-order: the left subtree, the right
subtree, then the node that joins them. -/
def nodePts : ℕ → List ℕ → List (In (V L))
  | 0, _ => []
  | d + 1, ds => nodePts d (ds.take (2 ^ d)) ++ nodePts d (ds.drop (2 ^ d)) ++
      [.node (tree (digs p h h) d (ds.take (2 ^ d))) (tree (digs p h h) d (ds.drop (2 ^ d)))]
/-- The input that gives the digest of the stub `z`. It is a leaf input whose field `b` is the first half of the pair
`z.b` and whose digest argument is the second half. -/
def stubIn (z : Leaf ℕ (V L)) : In (V L) := .leaf { z with b := z.b.unpair.1 } z.b.unpair.2
/-- The two inputs that give a leaf's digest: the list input of the leaf with part 0, then the input of its stub. -/
def leafPts (lf : Leaf ℕ (V L)) : List (In (V L)) := [.list { lf with part := 0 }, stubIn (stub (digs p h h) lf)]
/-- The inputs that give a root's digest. They are the inputs of each leaf but the last and the tree of depth `Plan.lg
s.m` over those leaves' digests. Then come the last leaf, which holds the key, and the node that joins the tree's root
with it. -/
def rootPts (s : Sd L) (lvs : List (Leaf ℕ (V L))) : List (In (V L)) := let ds := lvs.dropLast.map (leafDig (digs p h h))
  lvs.dropLast.flatMap (leafPts p h) ++ nodePts p h (Plan.lg s.m) ds ++ lvs.getLast?.toList.flatMap fun z =>
    [.leaf z 0, .node (tree (digs p h h) (Plan.lg s.m) ds) ((digs p h h).leaf z 0)]
/-- The inputs that give the root of the totals: a list input for each total whose field `l` is nonzero, then the tree of
depth `Plan.lg s.m` over the totals' digests. -/
def sumPts (s : Sd L) (zs : List (Leaf ℕ (V L))) : List (In (V L)) :=
  (zs.filter (·.l ≠ 0)).map .list ++ nodePts p h (Plan.lg s.m) (totalDigs (digs p h h) zs)
/-- The node inputs along a path from the digest `v` at the place `n`. At each level, the current digest goes left if the
place is even and right otherwise, with the next sibling in `ws` on the other side. -/
def pathPts (v n : ℕ) : List ℕ → List (In (V L))
  | [] => []
  | w :: ws => let x : In (V L) := if n % 2 = 0 then .node v w else .node w v; x :: pathPts (h x).1 (n / 2) ws
section
variable (c : Ctx Common.Fq (V L) ℕ) (x : Proc ℕ (V L)) (way : Way (V L))
/-- The calls of the one chain that an action reads anew. Deal actions read the dealer's chain of their header. A check
reads its check chain, and a take reads the kings input. An endorsement at step 1 reads the held check proof. A
multiplication send or a step-2 echo reads the multiplication chain. Other actions read none. -/
def chainPts : Local ℕ (V L) → List (In (V L))
  | .deal (.deal s b keys N) => (((c.live x s).filter fun _ => (c.actDeal .none x s b keys N).isSome).bind fun y =>
      (c.prevFor .none x s b).map fun prev => ptsD h s y.1 (header (digs p h h) c s y.1 prev N keys y.2)).getD []
  | .deal (.good s i Hd) => ptsD h s i Hd
  | .deal (.forward s b i _) => ((x.firstHd s b i).map (ptsD h s i)).getD []
  | .deal (.rebuild s b i _) | .deal (.confirm s b i _) | .deal (.relay s b i ..) =>
      ((countedHere .none x s b i).map (ptsD h s i)).getD []
  | .arith (.check s st) => ((c.live x s).bind fun y => (c.mulOn .none x s st 1).bind fun pub => (x.heldDigest s st).map fun dg =>
      ptsK h s st y.1 (c.checkOn .none s pub st y.1 dg (c.myPt x s))).getD []
  | .arith (.take s st _) => ((x.heldDigest s st).map In.kings).toList
  | .arith (.endsShow s st 1 j) => ((x.heldProof s st 1 j).map (ptsK h s st j)).getD []
  | .arith (.mulSend s st salts) => ((mulSend (digs p h h) c x s st salts).bind fun r => (c.gate .none x s st 2).bind fun pub =>
      r.facts.findSome? fun | .proved _ _ _ j pf => some (ptsM h s pub.deals st j pf) | _ => none).getD []
  | .arith (.proofEcho s st 2 j) => ((c.mulOn .none x s st 2).bind fun pub => (x.firstProof s st 2 j).map (ptsM h s pub.deals st j)).getD []
  | _ => []
/-- The leaves and stubs whose names match the session, header, dealer and position, each with its path of at most 8
siblings. Then come the named totals, each with its path of at most 7 siblings. -/
def wayPts (b : Local ℕ (V L)) : List (In (V L)) :=
  ((tested c x b).flatMap fun (s, i, Hd, l, lf) => if lf.sid = s ∧ lf.b = Hd.b ∧ lf.i = i ∧ lf.l = l then leafPts p h lf ++
      pathPts h (h (stubIn (stub (digs p h h) lf))).1 (s.members.idxOf lf.h) ((way.leaf l lf.h).take 8) else []) ++
    ((stubs x b).flatMap fun (s, i, Hd, l, z) => if z.sid = s ∧ z.b.unpair.1 = Hd.b ∧ z.i = i ∧ z.l = l then
      stubIn z :: pathPts h (h (stubIn z)).1 (s.members.idxOf z.h) ((way.leaf l z.h).take 8) else []) ++
    (summed c x b).flatMap fun (s, i, Hd, l) => let y := In.list (totLeaf s Hd.b i l (way.total l))
      y :: pathPts h (h y).1 (s.members.idxOf l) ((way.path l).take 7)
/-- The key leaves and the root inputs of the trees that the action reads. The list is empty unless `guard` accepts the
action's paths. -/
def woodPts (b : Local ℕ (V L)) : List (In (V L)) := if guard c x way (digs p h h) b then
  (keyed c x b).map (fun (s, i, Hd, l, _, k) => .leaf (keyLeaf s Hd.b i l k) 0) ++
    (trees c x b).flatMap fun z => rootPts p h z.1 z.2.2.2.2 else []
/-- The vector inputs that the action reads, each named by session, step, position and index. -/
def vecPts (b : Local ℕ (V L)) : List (In (V L)) := (vecs c x b).map fun (s, st, j, k, e) => .vec (s, st, j, k) e
/-- The inputs of each root of totals that the action reads. -/
def totPts (b : Local ℕ (V L)) : List (In (V L)) := (sums c x (digs p h h) b).flatMap fun z => sumPts p h z.1 z.2.2.2.2
/-- Whether an action reads its header's chain before everything else. This holds for every deal action except the dealing
itself. -/
def Early : Local ℕ (V L) → Bool | .deal (.deal ..) => false | .deal _ => true | _ => false
/-- The inputs in the order in which an action reads them. An early action reads its chain first, then paths, keys and
trees, and vectors. A dealing hashes its trees, makes call 0, hashes its totals and goes on with the chain. -/
def actPts (b : Local ℕ (V L)) : List (In (V L)) := let ch := chainPts p h c x b
  (if Early b then ch else []) ++ wayPts p h c x way b ++ woodPts p h c x way b ++ vecPts c x b ++
    if Early b then [] else ch.take 1 ++ totPts p h c x b ++ ch.drop 1
theorem mem_actPts {b y} : y ∈ actPts p h c x way b ↔ y ∈ wayPts p h c x way b ∨ y ∈ woodPts p h c x way b ∨
    y ∈ totPts p h c x b ∨ y ∈ vecPts c x b ∨ y ∈ chainPts p h c x b := by
  have e : y ∈ chainPts p h c x b ↔ y ∈ (chainPts p h c x b).take 1 ∨ y ∈ (chainPts p h c x b).drop 1 := by
    rw [← List.mem_append, List.take_append_drop]
  unfold actPts
  by_cases k : Early b = true
  · have t : totPts p h c x b = [] := by
      cases b with
      | deal a => cases a <;> first | rfl | cases k
      | _ => rfl
    simp only [if_pos k, t, List.mem_append, List.not_mem_nil, or_false, false_or]
    tauto
  · simp only [if_neg k, List.mem_append, List.not_mem_nil, false_or]
    rw [e]
    tauto
end
/-- The inputs that a message names. A frame with a check names the check's chain. Other messages name none. -/
def msgPts : Msg ℕ (V L) → List (In (V L))
  | .frame ⟨s, j, _, _, _, .check st pf⟩ => ptsK h s st j pf
  | _ => []
/-- The inputs that a call reads in the state `σ`. A local action of a running process reads `actPts`. An arrival reads
the chain named by the delivered message, and an injection reads that of the injected message. Other calls read none. -/
def reads : Call (V L) → State ℕ (V L) → List (In (V L))
  | .act a way, σ => match named p τ ς σ a with
    | some (.loc pid b) => (σ.running pid).elim [] fun x => actPts p h (game p u H h τ π) x way b
    | some (.arrive _ n) => σ.net[n]?.elim [] fun y => msgPts h y.x.2
    | some (.inject _ _ m) => msgPts h m
    | _ => []
  | _, _ => []
/-- The game as a handler under each hash function `h`. It gives the replies, the inputs that each call reads, the hash
calls, and `Met` as the inputs on which a state rests. -/
def look (Met : (In (V L) → Ans L) → (In (V L) → Prop) → State ℕ (V L) → Prop) :
    Common.Link.Look (In (V L)) (Ans L) (Call (V L)) Call.Reply (State ℕ (V L)) :=
  ⟨fun h => reply p u H h τ ς π, fun h => reads p u H h τ ς π, fun | .hash x => some x | _ => none, Met⟩
def part : In (V L) → Option ℕ
  | .deal .. | .check .. | .prove .. => some 0 | .totals .. => some 1 | .kings _ => some 30
  | .next _ k _ => if 1 ≤ k ∧ k ≤ 30 then some k else none | _ => none

section
variable (D : Finset (In (V L) × Ans L))
/-- An input of the record `D` whose answer has the digest `d`, if there is one. If several have it, an arbitrary one is
chosen. -/
def find (d : ℕ) : Option (In (V L)) := if e : ∃ y ∈ D, (y.2.1 : ℕ) = d then some e.choose.1 else none
/-- The digest at the place `n` at depth `k` below the digest `d`. It follows the node inputs of `D`, going left when `n <
2 ^ k`. -/
def below : ℕ → ℕ → ℕ → Option ℕ
  | 0, d, _ => some d
  | k + 1, d, n => (find D d).bind fun | .node l r => if n < 2 ^ k then below k l n else below k r (n - 2 ^ k) | _ => none
/-- The slice with the digest `d` on the names of `z`, with part 0. It is given only if the slice has fewer than 2^30
entries. -/
def sliceIn (z : Leaf ℕ (V L)) (d : ℕ) : Option (List (V L)) := (find D d).bind fun
  | .list w => if { w with frag := [] } = { z with part := 0, frag := [] } ∧ w.frag.length < 2 ^ 30 then some w.frag else none
  | _ => none
/-- The leaf `z` with the slice of digest `d`, if there is one. Otherwise `z` gets a filler of 2^30 + `d` zeros, which is
longer than each slice and names `d`. -/
def filled (z : Leaf ℕ (V L)) (d : ℕ) : Leaf ℕ (V L) := { z with frag := (sliceIn D z d).getD (.replicate (2 ^ 30 + d) 0) }
/-- A stub, a leaf with an empty fragment, opens to its leaf. Any other leaf gets a prefix of 2^30 ones, a mark that no
leaf of a stub has. -/
def openStub (z : Leaf ℕ (V L)) : Leaf ℕ (V L) := if z.frag = [] then filled D { z with b := z.b.unpair.1 } z.b.unpair.2
  else { z with frag := .replicate (2 ^ 30) 1 ++ z.frag }
/-- The root of the members' leaves and the key hash under the root `z`, read from the node input with the digest `z.h -
130`. -/
def halves (z : Leaf ℕ (V L)) : Option (ℕ × ℕ) := (find D (z.h - 130)).bind fun | .node t k => some (t, k) | _ => none
/-- The leaf under the root `z` at the place of the member `j`, with the names of `z`, and the digest of its slice. -/
def leafIn (z : Leaf ℕ (V L)) (j : ℕ) : Option (Leaf ℕ (V L) × ℕ) :=
  (((halves D z).bind fun y => below D (Plan.lg z.sid.m) y.1 (z.sid.members.idxOf j)).bind (find D)).bind fun
    | .leaf w d => if w = ⟨z.sid, z.b, z.i, z.l, j, w.part, []⟩ then some (w, d) else none | _ => none
/-- The key leaf under the root `z`, with the names of `z` and digest argument 0. -/
def keyIn (z : Leaf ℕ (V L)) : Option (Leaf ℕ (V L)) := ((halves D z).bind fun y => find D y.2).bind fun
  | .leaf w d => if w = keyLeaf z.sid z.b z.i z.l w.part ∧ d = 0 then some w else none | _ => none
/-- The members whose items are empty, decoded from the name `z.l - 129` of the totals' root `z`. -/
def empties (z : Leaf ℕ (V L)) : List ℕ := Denumerable.ofNat (List ℕ) (z.l - 129)
/-- The total at the place of `j` under the totals' root `z`. At the dealer and at members with empty items, the place
must hold the zero digest, and the result is an empty total. -/
def sumIn (z : Leaf ℕ (V L)) (j : ℕ) : Option (Leaf ℕ (V L)) :=
  (below D (Plan.lg z.sid.m) (z.h - 130) (z.sid.members.idxOf j)).bind fun e =>
    if j = z.i ∨ j ∈ empties z then (if e = 0 then some (totLeaf z.sid z.b z.i 0 []) else none) else (find D e).bind fun
      | .list w => if w = totLeaf z.sid z.b z.i j w.frag then some w else none | _ => none
/-- The tree of depth `Plan.lg s.m` below `d` holds zero digests at each place from `s.m` on. -/
def Fills (s : Sd L) (d : ℕ) : Prop := ∀ n < 2 ^ Plan.lg s.m, s.m ≤ n → below D (Plan.lg s.m) d n = some 0
/-- Opens a list that holds one root. A root with `l` up to 128 opens to its members' leaves and the key, and a larger `l`
to the totals. Missing parts become fillers at position 0. The root follows unless the opening is complete. Any other
list goes to position 0. -/
def openRoot (r : List (Leaf ℕ (V L))) : List (Leaf ℕ (V L)) :=
  match r with
  | [] => []
  | z :: r' => if r' = [] ∧ 130 ≤ z.h ∧ z.part = 0 ∧ z.frag = [] ∧ z.sid.n ≤ 128 ∧ z.sid.members ≠ [] ∧ z.l ≠ 0 then
      if z.l ≤ 128 then
        z.sid.members.map (fun j => (leafIn D z j).elim { z with l := 0, h := j } fun y => filled D y.1 y.2) ++
          (keyIn D z).getD { z with l := 0, h := 0 } ::
          if (∀ j ∈ z.sid.members, ∃ y ∈ leafIn D z j, (sliceIn D y.1 y.2).isSome) ∧ (keyIn D z).isSome ∧
            ∃ y ∈ halves D z, Fills D z.sid y.1 then [] else [z]
      else z.sid.members.map (fun j => (sumIn D z j).getD { z with l := 0, h := j }) ++
        if (∀ j ∈ z.sid.members, (sumIn D z j).isSome) ∧ Fills D z.sid (z.h - 130) ∧
          empties z = z.sid.members.filter fun j => decide (j ≠ z.i ∧ j ∈ empties z) then [] else [z]
    else r.map (fun lf => { lf with l := 0, h := Nat.pair lf.l lf.h }) ++ [{ z with l := 0, h := 0 }]
/-- Swaps a digest and the vector that it opens to, for the name (`s`, `st`, `j`, `k`) in the record `D`. Entries without
a match stay as they are. -/
def openVec (s : Sd L) (st : Step) (j k : ℕ) (e : List (V L) × ℕ) : List (V L) × ℕ :=
  if e.1 = [] then match find D e.2 with
    | some (.vec y e') => if y = (s, st, j, k) ∧ e'.1 ≠ [] then e' else e
    | _ => e
  else if k' : ∃ y : Ans L, (In.vec (s, st, j, k) e, y) ∈ D ∧ find D y.1 = some (.vec (s, st, j, k) e) then ([], k'.choose.1) else e
/-- The opening that the record `D` gives, built from `openRoot`, `openVec` and `openStub`. -/
def opn : Opn ℕ (V L) := ⟨openRoot D, openVec D, openStub D⟩
/-- The way back, which reads no hidden part. Roots close through a chosen inverse of `openRoot` that sees only the
digests of the opened leaves. Vectors close through an inverse of `openVec`, and stubs stay as they are. -/
def cls : Opn ℕ (V L) := ⟨fun r => Function.invFun (fun r => (openRoot D r).map (digest p)) (r.map (digest p)),
  fun s st j k => Function.invFun (openVec D s st j k), id⟩
end

/-- The tables and a list of actions with their paths. -/
structure Scene (L : Type) [Field L] [Algebra Common.Fq L] where
  /-- The key setup. -/
  (p : Game.Setup L)
  /-- The public data. -/
  (u : Public)
  /-- The hash from bytes to circuit outputs. -/
  (H : Common.Bytes → Common.Out)
  /-- The hash function on inputs. -/
  (h : In (V L) → Ans L)
  /-- The offsets at each place. -/
  (τ : Place (V L) → V L)
  /-- The number given to each salt name. -/
  (ς : SaltName (V L) → ℕ)
  /-- The value of each pad name. -/
  (π : PadName L → V L)
  /-- The actions of the run, each with its paths. -/
  (l : List (Act ℕ (V L) × Way (V L)))
namespace Scene
variable (S : Scene L)
/-- The state and the record after the first `k` actions, run through the handler under `h` from the initial state and an
empty record. -/
def at' (k : ℕ) : State ℕ (V L) × List (In (V L)) := (S.l.take k).foldl (fun z y =>
  ((look S.p S.u S.H S.τ S.ς S.π fun _ _ _ => True).kept oracle S.h (.act y.1 y.2) z).2) (.init, [])
/-- The game under the scene's tables. -/
def c : Ctx Common.Fq (V L) ℕ := game S.p S.u S.H S.h S.τ S.π
/-- The input–answer pairs of `h` on the record of the whole run. -/
def D : Finset (In (V L) × Ans L) := Common.Link.graph S.h (S.at' S.l.length).2
/-- The opening that the record of the whole run gives. -/
def O : Opn ℕ (V L) := opn S.D
/-- The setup whose tag reads a DEAL through the way back. -/
def q : Game.Setup L := { S.p with tag := fun y => S.p.tag ((cls S.p S.D).sts y) }
/-- The digest at the given index of the honest prover's own step-2 proof for the session, step and position of `y`, taken
from the final state. It is 0 if there is none. -/
def e (y : SaltName (V L)) : ℕ := ((S.at' S.l.length).1.procs.findSome? (·.mem.findSome? fun
  | .proved s st 2 j pf => if (s, st, j) = (y.1, y.2.1, y.2.2.1) then pf.hashes[y.2.2.2 - 1]?.map (·.2) else none
  | _ => none)).getD 0
/-- The tables of the game with digests, on opened objects. They and `q` are fixed after the run, from its record.
Multiplication calls under rule M2 read `e` at each entry that `p.pair` marks as between honest positions. So they
agree with the game's calls only on an honest prover's own proof. -/
def t : Tabs L := let B := cls S.p S.D
  ⟨S.u, S.H, inField sidOf fun z => calls S.h S.τ (match z with
      | .deal s i n Hd => .deal s i n (B.hd Hd) | .kings dg => .kings (B.dg dg)
      | .check s st j b pf => .check s st j b (B.pf s st 1 j pf) | z => z),
    inField (·.s) fun y =>
      let hs := y.pf.hashes.mapIdx fun k z =>
        if S.p.pair y.s y.j (k + 1) then ([], S.e (y.s, y.st, y.j, k + 1)) else B.V y.s y.st y.j (k + 1) z
      muls S.h { y with ds := y.ds.map B.sts, pf := { y.pf with hashes := hs } }, S.ς, S.π⟩
/-- The state of the game with digests that stands for `σ`. The function opens `σ` with `O`, then moves it under `q` and
`t`. -/
def N (σ : State ℕ (V L)) : State ℕ (V L) := (mv S.q S.t).state (S.O.state σ)
/-- The paths of the action pass. For each local step of a running process that changes the process, `guard` accepts the
action's paths. -/
def Passes (σ : State ℕ (V L)) (y : Act ℕ (V L) × Way (V L)) : Prop := ∀ pid b x, named S.p S.τ S.ς σ y.1 = some (.loc pid b) →
  σ.running pid = some x → Changed b → guard S.c x y.2 (digs S.p S.h S.h) b
/-- The action of the game with digests that stands for the action `a`, if there is one. It names a proof as the view of
that game shows it. It reads the state and the action through `S.O`, so it does not see what `S.O` drops. It hides the
payload of an injected frame with `veilPay` and keeps every other action unchanged. -/
def lift (σ : State ℕ (V L)) : Act ℕ (V L) → Option (Act ℕ (V L))
  | .loc pid (.send s l y) => Digests.named S.q (Digests.held S.q S.t (S.O.state σ)) (.loc pid (.send s l y))
  | a@(.loc _ (.deal (.good ..))) | a@(.inject ..) | a@(.read ..) =>
      (named S.p S.τ S.ς σ a).map fun a => match (mv S.q S.t).act (S.O.state σ) (S.O.act σ a) with
        | .inject pid q (.frame fr) => .inject pid q (.frame { fr with pay := S.p.veilPay fr.sid fr.src False fr.pay })
        | a => a
  | a => some a
/-- The actions of the game with digests that stand for the first `k` steps of the run `S.l`. A step that passes
`S.Passes` at its state maps through `lift`. Every other step gives no action. -/
def acts (k : ℕ) : List (Act ℕ (V L)) := (S.l.take k).zipIdx.filterMap fun (y, n) =>
  if S.Passes (S.at' n).1 y then S.lift (S.at' n).1 y.1 else none
/-- The conditions that the lift needs. The field `ok` says that the setup `S.p` is in range. The field `binds` says that
B1 binds on bits: two idempotent values with equal parts on the first 256 positions are equal. The field `lies` puts
each value in the field of its session. The field `apart` says that no two heads in `S.D` are equal. -/
structure Ok : Prop where
  ok : S.p.Ok
  binds : ∀ r r' : V L, r * r = r → r' * r' = r' → S.u.1.part 0 256 r = S.u.1.part 0 256 r' → r = r'
  lies : Lies sidOf S.τ
  apart : ¬ Common.HashChain.Clash (fun y : Ans L => (y.1 : ℕ)) S.D
end Scene
end Gyre.Async.Hashed
