import Refine.SeedEngine.Statement.Sizes
import Refine.SeedEngine.Statement.CoversShort
/-! # The replies of the honest coordinator

Algorithms 1, 2, 5 and 7 and the bundles of section 9 of specs/seed-engine.md, as the coordinator runs them. Messages and replies are
listed by the ranks of the targets. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The ranks of the targets, and the holder with rank j. -/
def ranks (P : Plan) : List ℕ := List.range (allTargets P).length
def holder (P : Plan) (j : ℕ) : ℕ := (allTargets P)[j]!
/-- len bytes from byte a on. -/
def piece (b : Bytes) (a len : ℕ) : Bytes := (b.drop a).take len
/-- The sum of some vectors, unless one of them is malformed. -/
def sumOf (ring : Ring) (count : ℕ) (parts : List Bytes) : Option Vec :=
  (parts.mapM (decode ring count)).map fun l => l.foldl Vec.add (.zero ring count)

/-! ## Join and Verdict -/
/-- The sums toward rank v. Each sender lists, for each other target, one element in each ring. -/
def toward (P : Plan) (rings : List Ring) (senders : List ℕ) (m : List Bytes) (v : ℕ) : Option Bytes :=
  ((List.range rings.length).mapM fun i => (sumOf rings[i]! 1 ((senders.filter (· ≠ v)).map fun j =>
    piece m[j]! (eachBytes rings * (if j < v then v - 1 else v) + eachBytes (rings.take i)) (ringBytes rings[i]! 1))).map
      (encode (deg P) rings[i]!)).map List.flatten
/-- The replies, unless a message has another length or a malformed element. -/
def exchange (P : Plan) (rings : List Ring) (senders : List ℕ) (m : List Bytes) : Option (List Bytes) :=
  if ∀ j ∈ ranks P, m[j]!.length = if j ∈ senders then eachBytes rings * ((ranks P).length - 1) else 0 then
    (ranks P).mapM (toward P rings senders m) else none

/-! ## Bundles -/
/-- The points of the bundle of residues, which follows that of bits. -/
def residuePoints (P : Plan) (r : ℕ) (b : Bytes) : Option (List ℕ) :=
  unpackQ (bundle P r .Residue) (piece b (deg P * bundle P r .Bit / 8) (ringBytes .Residue (bundle P r .Residue)))
/-- The values of point i on slot s, by interpolation over all preparers. -/
def onSlotE (P : Plan) (r : ℕ) (m : List Bytes) (s i : ℕ) : K := ∑ j ∈ members (preparers P),
  weight (pointE (deg P)) (slotE P.terms s) (preparers P) j * planePoint (deg P) (bundle P r .Bit) m[j]! i
def onSlotQ (P : Plan) (r : ℕ) (m : List Bytes) (s i : ℕ) : Fq := ∑ j ∈ members (preparers P),
  weight pointQ (slotQ s) (preparers P) j * (((residuePoints P r m[j]!).getD [])[i]! : ℕ)
/-- The same for the bundle modulo p, which comes third. -/
def shortPoints (P : Plan) (r : ℕ) (b : Bytes) : Option (List ℕ) := unpackS (bundle P r .Short)
  (piece b (deg P * bundle P r .Bit / 8 + ringBytes .Residue (bundle P r .Residue)) (ringBytes .Short (bundle P r .Short)))
def onSlotS (P : Plan) (r : ℕ) (m : List Bytes) (s i : ℕ) : Fs := ∑ j ∈ members (preparers P),
  weight pointS (slotS s) (preparers P) j * (((shortPoints P r m[j]!).getD [])[i]! : ℕ)
/-- The bytes of the bundle modulo 2^n, which follows those of bits, of residues and of greater n. -/
def ringPiece (P : Plan) (r n : ℕ) (b : Bytes) : Bytes :=
  piece b (bundledFirst P r + ringBundled P ((ringBundles P r).filter (n < ·.1))) (ringBundled P ((ringBundles P r).filter (·.1 = n)))
def ringPoints (P : Plan) (r n : ℕ) : ℕ := (bundle P r (zRing n) + deg P - 1) / deg P
def onSlotZ (P : Plan) (r : ℕ) (m : List Bytes) (n s i : ℕ) : Lam n := ∑ j ∈ members (preparers P),
  weight (pointZ (deg P) n) (slotZ P.terms n s) (preparers P) j * ringPoint (deg P) n (ringPoints P r n) (ringPiece P r n m[j]!) i
/-- No fill bit of these bundles is set. -/
def RingsFit (P : Plan) (r : ℕ) (b : Bytes) : Prop := ∀ a ∈ ringBundles P r, (unpack a.1 (deg P * a.2) (ringPiece P r a.1 b)).isSome
/-- The reply to place number i of round r, if it is packed. In a bundle of c points of bits or modulo 2^n, lane b c + a of a slot is
coefficient b of point a. -/
def unpacked (P : Plan) (r : ℕ) (m : List Bytes) (i : ℕ) : Vec :=
  let s := step P (places P r)[i]!
  let lanes := List.range' (lanesIn P s.ring s.slot.val ((places P r).take i)) s.count.val
  if s.ring = .Bit then .k (lanes.map fun l =>
    bitK ((coords (deg P) (onSlotE P r m s.slot.val (l % bundle P r .Bit))).testBit (l / bundle P r .Bit)))
  else match s.ring with
    | .Z n => numbersOf n.val (lanes.map fun l =>
      (coordsZ (deg P) n.val (onSlotZ P r m n.val s.slot.val (l % ringPoints P r n.val)))[l / ringPoints P r n.val]!)
    | .Short => .ten (lanes.map (onSlotS P r m s.slot.val))
    | _ => .q (lanes.map (onSlotQ P r m s.slot.val))

/-! ## Places -/
def sendersOf (P : Plan) (s : Step) : List ℕ := (ranks P).filter fun j => Sends s (holder P j)
/-- The part of rank j for place number i of round r. -/
def partIn (P : Plan) (r : ℕ) (m : List Bytes) (i j : ℕ) : Bytes :=
  piece m[j]! (sentBy P r (holder P j) ((places P r).take i)) (sent (step P (places P r)[i]!))
/-- The bytes of a list of void bits. -/
def listBytes (s : Step) (k : Cut) : ℕ := (s.count.val / k.group.val + 7) / 8
/-- The void bits and the cells of a sender. -/
def cellsOf (s : Step) (k : Cut) (part : Bytes) : Option (ℕ × List ℕ) :=
  (unpackBits (s.count.val / k.group.val) (part.take (listBytes s k))).bind fun voids =>
    (unpack k.bits.val s.count.val (part.drop (listBytes s k))).map (voids, ·)
/-- A sum of cells, rounded to the bits of the reply. -/
def rounded (k : Cut) (sum : ℕ) : ℕ :=
  (sum + k.offset.val + 2 ^ (k.bits.val - k.kept.val) / 2) / 2 ^ (k.bits.val - k.kept.val) % 2 ^ k.kept.val
/-- Puts a public vector in its place. -/
def put (p : Option Public) (v : Vec) (x : ℕ → Vec) : ℕ → Vec := p.elim x fun p => Function.update x p.val v
/-- What a place gives: lists of void bits with the ranks of their senders, the sum, and the change of the public vectors. -/
structure Answer where
  place : Step
  lists : List (ℕ × Bytes)
  sum : Bytes
  keep : (ℕ → Vec) → ℕ → Vec
/-- The answer at a cut place, from the parts with the ranks of their senders. -/
def cutAnswer (s : Step) (k : Cut) (parts : List (ℕ × Bytes)) : Option Answer :=
  (parts.mapM fun x => cellsOf s k x.2).map fun l =>
    let groups := s.count.val / k.group.val
    let values := (List.range s.count.val).map fun a => rounded k (l.map (·.2[a]!)).sum
    let voids := Vec.k ((List.range (groups * l.length)).map fun a => bitK (l[a / groups]!.1.testBit (a % groups)))
    ⟨s, parts.map fun x => (x.1, x.2.take (listBytes s k)), pack k.kept.val values, put s.public (residuesOf values) ∘ put s.voids voids⟩
/-- Step 5 of Algorithm 2 for place number i, unless a part is malformed. -/
def answer (P : Plan) (r : ℕ) (m : List Bytes) (i : ℕ) : Option Answer :=
  let s := step P (places P r)[i]!
  match s.kind with
  | .Cut k => cutAnswer s k ((sendersOf P s).map fun j => (j, partIn P r m i j))
  | _ => (if s.packed.isSome then some (unpacked P r m i) else sumOf s.ring s.count.val ((sendersOf P s).map (partIn P r m i))).map fun v =>
    ⟨s, [], encode (deg P) s.ring v, if s.mask = none then put s.public v else id⟩
/-- Holder v gets the sum of a place. -/
def Gets (s : Step) (v : ℕ) : Prop := match s.kind with
  | .Input p | .Note p => p.val ≠ v
  | .Loose t => t.val = v
  | _ => True
def IsLoose (s : Step) : Prop := ∃ t, s.kind = .Loose t
/-- The reply to rank v: all lists but its own, and the sums that it gets. -/
def replyTo (P : Plan) (l : List Answer) (v : ℕ) : Bytes :=
  l.flatMap fun a => ((a.lists.filter (·.1 ≠ v)).flatMap (·.2)) ++ if Gets a.place (holder P v) then a.sum else []
/-- The bytes e_r that enter the chain: all lists, and all sums but those of loose places. -/
def chained (l : List Answer) : Bytes := l.flatMap fun a => a.lists.flatMap (·.2) ++ if IsLoose a.place then [] else a.sum
/-- All messages have their lengths, and their bundles are well formed. -/
def Fits (P : Plan) (r : ℕ) (m : List Bytes) : Prop :=
  ∀ j ∈ ranks P, m[j]!.length = sentIn P r (holder P j) ∧ (residuePoints P r m[j]!).isSome ∧
    ((preparers P).testBit (holder P j) → RingsFit P r m[j]!) ∧ (shortPoints P r m[j]!).isSome
/-- The answers up to the first place with a malformed part. -/
def answers (P : Plan) (r : ℕ) (m : List Bytes) : List Answer :=
  if Fits P r m then ((List.range (places P r).length).takeWhile fun i => (answer P r m i).isSome).filterMap (answer P r m) else []
/-- The sums of the Verdict of round r toward rank v, from the bytes after the places. A batch has none. -/
def verdictTo (P : Plan) (r : ℕ) (m : List Bytes) (v : ℕ) : Option Bytes :=
  toward P (ringsIn P r) (ranks P) ((ranks P).map fun j => m[j]!.drop (sentBy P r (holder P j) (places P r))) v
def Passes (P : Plan) (r : ℕ) (m : List Bytes) : Prop :=
  Fits P r m ∧ (∀ i < (places P r).length, (answer P r m i).isSome) ∧ ∀ v ∈ ranks P, (verdictTo P r m v).isSome

/-! ## Seals -/
/-- The tags of all other guards toward holder j, from the ends of their messages. -/
def tagsToward (P : Plan) (r : ℕ) (m : List Bytes) (j : ℕ) : Bytes := (ranks P).flatMap fun i => let l := holder P i
  if (guards P).testBit l ∧ j ∈ besides (sealers P r) l then piece m[i]! (sentIn P r l + 32 * (besides (sealers P r) l).idxOf j) 32 else []
/-- The messages without tags and seals. A message of another length gives one of another length. -/
def unsealed (P : Plan) (r : ℕ) (g : Bytes) (m : List Bytes) : List Bytes :=
  if guards P = 0 then m else (ranks P).map fun i => let j := holder P i
    if m[i]!.length ≠ sentIn P r j + tagBytes P r j then List.replicate (sentIn P r j + 1) 0
    else if (sealers P r).testBit j then underSeal (guards P) r j g (tagsToward P r m j) (m[i]!.take (sentIn P r j)) else m[i]!.take (sentIn P r j)
/-- The sum of tags that ends the reply to rank v, if its message is sealed and holds a list. -/
def sumTo (P : Plan) (r : ℕ) (m : List Bytes) (v : ℕ) : Bytes :=
  if guards P ≠ 0 ∧ (listers P r).testBit (holder P v) then tagSum (tagsToward P r m (holder P v)) else []

/-! ## The coordinator -/
/-- Its state: the last digest, the next step (0 for Join, then the rounds, then Verdict; none after a malformed message), and the
public vectors. -/
structure Coordinator where
  g : Bytes
  next : Option ℕ
  publics : ℕ → Vec
/-- One step. Messages out of turn, or not one for each target, change nothing, and a run has no Join and no Verdict of its own. -/
def coordinate (P : Plan) (x : Coordinator) (m : List Bytes) : Except Abort (List Bytes) × Coordinator :=
  match x.next with
  | none => (.error .Order, x)
  | some r =>
    if m.length ≠ (ranks P).length ∨ rounds P + 1 < r ∨ P.run ∧ (r = 0 ∨ r = rounds P + 1) then (.error .Order, x)
    else if 1 ≤ r ∧ r ≤ rounds P then
      let u := unsealed P r x.g m
      let l := answers P r u
      let publics := l.foldl (fun y a => a.keep y) x.publics
      if Passes P r u then
        (.ok ((ranks P).map fun v => replyTo P l v ++ (verdictTo P r u v).getD [] ++ sumTo P r m v),
          ⟨digest "seed-engine/chain" (le 2 r ++ x.g ++ chained l), some (r + 1), publics⟩)
      else (.error .Malformed, ⟨x.g, none, publics⟩)
    else
      let out := if r = 0 then exchange P [.K] (ranks P) m
        else exchange P (checkRings P) ((ranks P).filter fun j => (preparers P).testBit (holder P j)) m
      (orElse .Malformed out, { x with next := out.map fun _ => r + 1 })

/-! ## The view of a target -/
/-- The pieces of a place as holder v reads them: whether the piece is one of its own lists, its bytes, and whether it enters the
chain. -/
def portions (s : Step) (v : ℕ) : List (Bool × ℕ × Bool) := match s.kind with
  | .Input p | .Note p => [(decide (p.val = v), size s, true)]
  | .Loose _ => [(false, replied s v, false)]
  | .Cut k => ((listed s.senders.val).map fun j => (decide (j = v), listBytes s k, true)) ++ [(false, (s.count.val * k.kept.val + 7) / 8, true)]
  | _ => [(false, size s, true)]
/-- Step 6 of Algorithm 2: the own lists are put in place, and loose places are left out. -/
def rebuild : List (Bool × ℕ × Bool) → Bytes → Bytes → Bytes
  | [], _, _ => []
  | (true, len, _) :: l, reply, own => own.take len ++ rebuild l reply (own.drop len)
  | (false, len, c) :: l, reply, own => (if c then reply.take len else []) ++ rebuild l (reply.drop len) own
def rebuilt (P : Plan) (r v : ℕ) (reply own : Bytes) : Bytes := rebuild ((places P r).flatMap fun p => portions (step P p) v) reply own
/-- The lists in the message b of holder v: its inputs, its notes and its void bits. -/
def ownLists (P : Plan) (r v : ℕ) (b : Bytes) : Bytes := (List.range (places P r).length).flatMap fun i =>
  let s := step P (places P r)[i]!
  piece b (sentBy P r v ((places P r).take i)) (if Sends s v then match s.kind with
    | .Input _ | .Note _ => size s
    | .Cut k => listBytes s k
    | _ => 0 else 0)

/-- **One chain.** If the coordinator answers a round, each reply has the length that its target expects, and the target rebuilds
from it and its own lists the bytes that entered the chain at the coordinator. On plans with guards m holds the messages as the coordinator
opened them, which are the target's own if the tags toward it are true, and the length leaves out the sum of tags. -/
def OneChain : Prop := ∀ P, Plain P → ∀ r m, 1 ≤ r → r ≤ rounds P → Passes P r m → ∀ v ∈ ranks P,
  let reply := replyTo P (answers P r m) v ++ (verdictTo P r m v).getD []
  reply.length = repliedTo P r (holder P v) + tailBytes P r ∧
  rebuilt P r (holder P v) reply (ownLists P r (holder P v) m[v]!) = chained (answers P r m)

end Refine.SeedEngine.Batch
