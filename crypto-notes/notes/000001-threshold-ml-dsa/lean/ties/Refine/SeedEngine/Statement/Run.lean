import Refine.SeedEngine.Statement.Name
import Refine.SeedEngine.Statement.Sizes
import Refine.SeedEngine.Statement.Parts
import Refine.SeedEngine.Statement.Replies
import Refine.SeedEngine.Statement.Bundle
import Refine.SeedEngine.Statement.Draw
import Refine.SeedEngine.Statement.CheckSlots
import Refine.SeedEngine.Statement.Lam
import Refine.SeedEngine.Statement.Link
import Rust.SeedEngineRun.Funs
/-! # A target in a batch

Algorithms 1, 2, 5 and 7 of specs/seed-engine.md as a machine on the state of one target. A step gives an answer or a refusal and the
next state. It halts where a stream holds too few good strings (for pads of rounds, covers and weights of ties within a cap of 2^56 bytes), or where the engine
would read a vector that is not there or
a kept star of other points than it now holds. The claims on the calls hold wherever the machine does not halt, and Safe says that no reply makes it halt for the second reason. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)

/-! ## Plans -/
/-- The sums of bits that stand after round r, the points that are dropped after it, and the given wires. -/
def waitsAt (P : Plan) (r : ℕ) : List ℕ := (List.range P.nodes.val.length).filter fun w => (node P w).ready.val = r ∧ Local (node P w).op
def dropsAt (P : Plan) (r : ℕ) : List ℕ := (List.range P.nodes.val.length).filter (lastRead P · = r)
def givens (P : Plan) : List ℕ := (List.range P.nodes.val.length).filter fun w => (node P w).op = .Given
/-- The bytes of a place in the own lists of holder v. -/
def ownBytes (s : Step) (v : ℕ) : ℕ := if Sends s v then match s.kind with
  | .Input _ | .Note _ => size s
  | .Cut c => listBytes s c
  | _ => 0 else 0
/-- Round r is the i-th after the last one that the link reads. -/
def AtLink (P : Plan) (i r : ℕ) : Prop := ∃ l ∈ P.link, r = l.after.val + i
/-- The tested wires of a ring and their blinds, one for each target, and as many in each further slot that the ring lists. The link adds one wire in each ring that tests ties. -/
def BlindsOk (P : Plan) (f : Folds) : Prop :=
  f.tested.val = (if f.last.isSome then 2 else if Check.order f = [] then 0 else 1) + (if ∃ t, GapIn P f.ring t then 1 else 0) ∧
  0 < f.tested.val ∧ ∀ w ∈ f.blinds :: f.further.val, IsWire P w.val f.ring (f.tested.val * (allTargets P).length)
/-- The rules on plans that the calls of a target in a batch need. They omit the rule on guards (Guarding.Rule), and Safe takes FlowOk besides. -/
structure RunOk (P : Plan) : Prop where
  plain : Plain P
  draw : DrawOk P
  readers : ReadersOk P
  check : Check.CheckOk P
  link : if P.link.isSome then LinkOk P ∧ P.ties.val ≠ [] else P.ties.val = []
  blinds : ∀ f ∈ P.folds.val, BlindsOk P f
  batch : P.run = false

/-- Keys that serve draws and bundles, with one pair key for each holder. -/
structure Paired (k : keys.Keys) : Prop extends Keyed k where
  pairs : k.pairs.val.length = k.terms.n.val
  marks : Marked k

/-! ## The state -/
structure Party where
  plan : Plan
  me : ℕ
  (setup rid g : Bytes)
  stage : run.Stage
  done : ℕ
  mem : Mem
  link : Option Linked
  claims : List Check.Claimed
  /-- The stream of the last round, and how far its coins are read. -/
  coins : Option (Tape × ℕ)
  (kept lists : Bytes)
  waiting : List (List ℕ)
  /-- The print of the keys, and the sum of tags that the next reply must hold. -/
  print : Option Bytes
  sum : Bytes
/-- The images of the powers of z in the check ring over 2^n, if the plan has one. -/
def Powers (P : Plan) (z : List lam.Lam) : Prop := if checkBits P = 0 then z = [] else ArePowersL (deg P) (checkBits P) z
/-- c holds the claim of a ring, or those of its slots. -/
def Holding (P : Plan) (f : Folds) (l : ℕ) (c : check.Claim) (σ : Check.Claimed) : Prop :=
  if f.by_slot.val = [] then Check.Claims P f l c σ else Check.Slots.Holds P f l c σ.all
/-- The state of the code holds x. A claim has passed the levels up to the last round. -/
structure Runs (r : run.Run) (x : Party) : Prop where
  fixed : r.plan = x.plan ∧ r.me.val = x.me ∧ bytes r.setup.val = x.setup ∧ bytes r.rid.val = x.rid ∧ IsSmall r.small (deg x.plan)
  view : bytes r.g.val = x.g ∧ r.stage = x.stage ∧ r.done.val = x.done ∧ bytes r.kept.val = x.kept ∧ bytes r.lists.val = x.lists
  store : Stands x.plan r.store x.mem
  link : Option.Rel (IsLinked x.plan) r.link x.link ∧
    ∀ y ∈ x.link, x.plan.link.isSome ∧ y.factors.length = x.plan.factors.val.length ∧
      (y.coin.isSome → ∀ l ∈ x.plan.link, l.after.val + 3 ≤ x.done)
  claims : r.claims.val.length = x.claims.length ∧ x.claims.length ≤ x.plan.folds.val.length ∧ ∀ i (h : i < r.claims.val.length),
    let f := x.plan.folds.val[i]!
    ∀ σ ∈ x.claims[i]?, Holding x.plan f (min (x.done - x.plan.weighed.val) f.blocks.val.length) r.claims.val[i] σ
  coins : Option.Rel (fun s c => Gives s c.1 c.2) r.coins x.coins
  waiting : r.waiting.val.map (nats ·.val) = x.waiting ∧ x.waiting.length = rounds x.plan + 1 ∧
    ∀ l ∈ x.waiting, ∀ w ∈ l, w < x.plan.nodes.val.length ∧ Local (node x.plan w).op
  tables : r.dropped.val.map (nats ·.val) = (List.range (rounds x.plan + 1)).map (dropsAt x.plan) ∧ nats r.given.val = givens x.plan
  panels : (r.panels.val.map fun w => (w.panel, w.slot)).Nodup ∧
    ∀ w ∈ r.panels.val, w.slot.val < x.plan.terms.slots.val ∧ IsWeight x.plan.terms w.panel.val x.me w.slot.val w
  bounds : x.me ∈ allTargets x.plan ∧ x.done ≤ rounds x.plan ∧ (x.stage = .Verdict → x.kept.length = eachBytes (checkRings x.plan)) ∧
    (x.stage = .Sent → x.done < rounds x.plan ∧
      x.lists.length = ((places x.plan (x.done + 1)).map fun p => ownBytes (step x.plan p) x.me).sum)
  unused : Powers x.plan r.z.val ∧ r.names.val = [] ∧ r.active.val = []
  seals : r.firm = none ∧ r.print.map (bytes ·.val.val) = x.print ∧ bytes r.sum.val.val = x.sum

/-- Why the machine halts. -/
inductive Halt | dry | missing
abbrev Halts := Except Halt
/-- An answer or a refusal, and the next state. -/
abbrev Move (α : Type) := Except Abort α × Party
def need (p : Prop) : Halts Unit := if p then .ok () else .error .missing
def draws {α : Type} (o : Option α) : Halts α := o.elim (.error .dry) .ok

/-! ## Join -/
/-- The MAC between the holder of k and l on the ends a and b. -/
def joinMac (k : keys.Keys) (id : Bytes) (l a b : ℕ) : Bytes := read (tape k l "seed-engine/join" (id ++ le 1 a ++ le 1 b)) 0 32
/-- Algorithm 1 up to the message of Join. -/
def start (k : keys.Keys) (s : name.Salt) (q : name.Request) (held : Bytes) (P : Plan) : Except Abort (Party × Bytes) :=
  if Admits q k s ∧ P.terms = k.terms ∧ P.parties.preparers = q.preparers ∧ P.parties.outsiders = q.outsiders ∧
      printOf k = saltPrint s ∧ GuardedAs P k then
    let id := rid q held
    let me := k.me.val
    let others := (allTargets P).erase me
    .ok (⟨P, me, bytes k.«name».val, id, id, .Joined, 0, ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩, none, [], none,
      others.foldl (fun sum v => xorBytes sum (joinMac k id v v me)) (List.replicate 32 0), [],
      (List.range (rounds P + 1)).map (waitsAt P), printOf k, List.replicate 32 0⟩, others.flatMap fun v => joinMac k id v me v)
  else .error .Order

namespace Party
variable (aes : Cipher) (k : keys.Keys) (x : Party)
def Prepares : Prop := (preparers x.plan).testBit x.me
/-- The keys bear the number, the name of the set-up, the terms and the print on which the target joined. -/
def On : Prop := k.me.val = x.me ∧ bytes k.«name».val = x.setup ∧ k.terms = x.plan.terms ∧ printOf k = x.print
/-- A stop erases points, values, stars, what was handed in, the link, the claims, the kept bytes and the own lists (these under the
feature sealed alone). Public vectors and coins stay, and so do the view, the print and the sum of tags. -/
def stop : Party := { x with stage := .Stopped, mem := ⟨fun _ => .none, fun _ => .none, x.mem.publics, fun _ => .none, []⟩, link := none,
                             claims := [], kept := [], lists := [] }
/-- Each refusal stops the run. -/
def ends {α : Type} (a : Move α) : Move α := match a.1 with
  | .ok _ => a
  | .error _ => (a.1, a.2.stop)

/-- The test of Join, and the draws of sources and masks. -/
def joined (reply : Bytes) : Halts (Move Unit) :=
  if reply.length ≠ 32 then pure (.error .Malformed, x) else if reply ≠ x.kept then pure (.error .Test, x) else
  let m := drawn aes x.plan k .Mask x.rid (drawn aes x.plan k .Source x.rid x.mem)
  if x.plan.link.isSome then do
    need (StartNeeds x.plan x.me m)
    pure (.ok (), { x with mem := linkStart x.plan x.me m, link := some (.start x.plan) })
  else pure (.ok (), { x with mem := m })

/-! ## The reply to a round -/
/-- The bytes of place number i of the next round, with the own lists in place. -/
def entry (reply : Bytes) (i : ℕ) : Bytes :=
  let before := ((places x.plan (x.done + 1)).take i).map (step x.plan)
  let s := step x.plan (places x.plan (x.done + 1))[i]!
  let rest := reply.drop (before.map (replied · x.me)).sum
  if IsLoose s then rest.take (replied s x.me) else rebuild (portions s x.me) rest (x.lists.drop (before.map (ownBytes · x.me)).sum)
/-- The vector of a place and its void bits, unless the bytes are malformed. -/
def opened (s : Step) (v : ℕ) (b : Bytes) : Option (Vec × Vec) := match s.kind with
  | .Cut c =>
    let n := (listed s.senders.val).length
    let groups := s.count.val / c.group.val
    ((List.range n).mapM fun j => unpackBits groups (piece b (j * listBytes s c) (listBytes s c))).bind fun l =>
      (unpack c.kept.val s.count.val (b.drop (n * listBytes s c))).map fun values =>
        (residuesOf values, .k ((List.range (groups * n)).map fun a => bitK (l[a / groups]!.testBit (a % groups))))
  | _ => if IsLoose s ∧ ¬ Gets s v then some (.none, .none) else (decode s.ring s.count.val b).map (·, .none)
/-- An input or kept place gives the wire μ + e, also in further slots. On bits its reply is stored only if the place is marked as read, which keep_under alone does. -/
def shows (P : Plan) (p : ℕ) (e : Vec × Vec) (m : Mem) : Mem :=
  let s := step P p
  let m : Mem := match s.mask, s.out with
    | some a, some o => { m with points := update (update m.points a.val .none) o.val ((m.points a.val).add e.1)
                                 values := update m.values a.val .none }
    | _, _ => m
  let m : Mem := { m with points := (s.also.val.foldl (init := m.points) fun v a =>
    update (update v a.1.val .none) a.2.val ((v a.1.val).add e.1)) }
  let m : Mem := { m with publics := put s.voids e.2 m.publics }
  if s.public = none then { m with handed := update m.handed p e.1 }
  else if s.ring = .Bit ∧ s.mask.isSome ∧ s.read = false then m else { m with publics := put s.public e.1 m.publics }
def openedAt (reply : Bytes) (i : ℕ) : Option (Vec × Vec) :=
  opened (step x.plan (places x.plan (x.done + 1))[i]!) x.me (x.entry reply i)
/-- The memory after the places up to the first malformed one. -/
def afterReply (reply : Bytes) : Mem :=
  ((List.range (places x.plan (x.done + 1)).length).takeWhile fun i => (x.openedAt reply i).isSome).foldl (init := x.mem) fun m i =>
    shows x.plan (places x.plan (x.done + 1))[i]! ((x.openedAt reply i).getD default) m
/-- The weights of the ties, after the first coin. -/
def weigh : Halts (Option Linked) := match x.link with
  | some y => if AtLink x.plan 1 x.done then do
      need (WeighNeeds x.plan y x.mem)
      some <$> draws (linkWeigh x.plan x.rid y x.mem)
    else pure x.link
  | none => pure none
/-- The levels of round x.done, on the coins t. It gives whether no coin is a node, the claims and the next place of t. -/
def fold (t : Tape) : Halts (Bool × List Check.Claimed × ℕ) := do
  let l := x.done - x.plan.weighed.val - 1
  need (x.claims ≠ [] → x.plan.weighed.val < x.done ∧
    ∀ f ∈ x.plan.folds.val, l < f.levels.val.length → Check.GroupsThere x.plan f x.mem l ∧ Check.KeptThere x.plan f x.mem l)
  draws ((x.plan.folds.val.zip x.claims).foldlM (init := (true, [], 64)) fun a c =>
    if a.1 ∧ l < c.1.levels.val.length then
      (Check.foldAt x.plan c.1 x.mem l t a.2.2 c.2).map fun b => (b.1.isSome, a.2.1 ++ [b.1.getD c.2], b.2)
    else some (a.1, a.2.1 ++ [c.2], a.2.2))
/-- Step 6 of Algorithm 2. -/
def taken (reply : Bytes) : Halts (Move Unit) :=
  let r := x.done + 1
  if reply.length ≠ repliedTo x.plan r x.me then pure (.error .Malformed, x)
  else if ∃ i < (places x.plan r).length, x.openedAt reply i = none then pure (.error .Malformed, { x with mem := x.afterReply reply })
  else do
    let t := oracle "seed-engine/chain" (le 2 r ++ x.g ++ rebuilt x.plan r x.me reply x.lists)
    let x := { x with mem := x.afterReply reply, g := read t 0 64, done := r }
    let link ← x.weigh
    let a ← x.fold t
    pure (if a.1 then .ok () else .error .Test, { x with link, claims := a.2.1, coins := some (t, a.2.2) })
/-- Step 4 of Algorithm 7: the reply without the sum of tags, if n bytes come before it. -/
def untagged (n : ℕ) (reply : Bytes) : Except Abort Bytes :=
  if reply.length ≠ n + sumBytes x.plan (x.done + 1) x.me then .error .Malformed
  else if n < reply.length ∧ reply.drop n ≠ x.sum then .error .Test else .ok (reply.take n)
def takenTagged (reply : Bytes) : Halts (Move Unit) := match x.untagged (repliedTo x.plan (x.done + 1) x.me) reply with
  | .error e => pure (.error e, x)
  | .ok b => x.taken b
def take (reply : Bytes) : Halts (Move Unit) :=
  (fun a => ends (a.1, { a.2 with stage := .Ready })) <$>
    if x.On k ∧ x.stage = .Joined then x.joined aes k reply else if x.On k ∧ x.stage = .Sent then x.takenTagged reply
    else pure (.error .Order, x)

/-! ## Before a message -/
/-- Forms the sums of bits that stand by now and whose operands are there. -/
def form : Party :=
  let a := x.waiting[x.done]!.foldl (init := (x.mem, [])) fun a w =>
    if Formable x.plan a.1 w x.me then (formed x.plan a.1 w x.me, a.2) else (a.1, a.2 ++ [w])
  { x with mem := a.1, waiting := x.waiting.set x.done a.2 }
def settle : Move Unit := ends (if x.stage = .Ready then (.ok (), x.form) else (.error .Order, x))
/-- The step of the link before the next message. -/
def linkStep : Halts (Move Unit) := match x.link with
  | none => pure (.ok (), x)
  | some y =>
    if AtLink x.plan 1 x.done then do
      need (SumsNeeds x.plan x.me x.mem)
      pure (match linkSums x.plan x.me y x.mem with
        | .ok m => (.ok (), { x with mem := m })
        | .error e => (.error e, x))
    else if AtLink x.plan 3 x.done then do
      need (ProveNeeds x.plan x.me y x.mem)
      let a ← draws (linkProve x.plan x.me x.rid x.g y x.mem)
      pure (.ok (), { x with link := some a.1, mem := a.2 })
    else if AtLink x.plan 4 x.done then do
      need (RowsNeeds x.plan y x.mem)
      pure (.ok (), { x with link := some (linkRows x.plan y x.mem).1, mem := (linkRows x.plan y x.mem).2 })
    else pure (.ok (), x)
/-- The caller has given all wires that stand by now. -/
def Complete : Prop := ∀ w ∈ givens x.plan, (node x.plan w).ready.val = x.done →
  (x.Prepares → (x.mem.points w).There) ∧ (Knows x.plan w x.me → (x.mem.values w).There)
/-- The claims of all check rings, under weights from the coins. -/
def weighRows : Halts Party := match x.coins with
  | none => pure x
  | some c => do
    need (x.claims = [] ∧ ∀ f ∈ x.plan.folds.val, Check.RowsThere x.plan f x.mem)
    let a ← draws (x.plan.folds.val.foldlM (init := ([], c.2)) fun a f =>
      (Check.batch x.plan f x.mem c.1 a.2).map fun b => (a.1 ++ [b.1], b.2))
    pure { x with claims := a.1, coins := some (c.1, a.2) }
/-- The wide panel hands in the values of the next level, and the narrow one the point of X before Open. -/
def handIn (h : ℕ → Vec) (c : Folds × Check.Claimed) : ℕ → Vec :=
  let l := x.done - x.plan.weighed.val
  let h := if l < c.1.levels.val.length ∧ x.plan.parties.wide.val.testBit x.me then
    update h (nats c.1.levels.val)[l]! (Check.values x.plan c.1 x.mem l c.2) else h
  c.1.last.elim h fun a => if (step x.plan a.2.val).round.val = x.done + 1 ∧ Sends (step x.plan a.2.val) x.me then
    update h a.2.val (Check.left x.plan x.mem c.2) else h
def prepare : Halts (Move Unit) :=
  if x.stage ≠ .Ready then pure (.error .Order, x) else
  let x := x.form
  if x.waiting[x.done]! ≠ [] then pure (.error .Order, x) else do
    let a ← if x.Prepares then x.linkStep else pure (.ok (), x)
    if a.1 ≠ .ok () then pure a else if ¬ a.2.Complete then pure (.error .Order, a.2) else do
      let x ← if x.Prepares ∧ x.done = x.plan.weighed.val then a.2.weighRows else pure a.2
      need (x.claims ≠ [] → x.plan.weighed.val ≤ x.done ∧
        ∀ f ∈ x.plan.folds.val, Check.GroupsThere x.plan f x.mem (x.done - x.plan.weighed.val))
      pure (.ok (), { x with stage := .Prepared, mem.handed := (x.plan.folds.val.zip x.claims).foldl x.handIn x.mem.handed })

/-! ## The message of a round -/
/-- The places of the next round for which the target sends a part. -/
def mine : List ℕ := (places x.plan (x.done + 1)).filter fun p => Sends (step x.plan p) x.me ∧ (step x.plan p).packed = none
/-- What the target tests before it sends place p. -/
def Owed (p : ℕ) : Prop :=
  let s := step x.plan p
  (s.packed.isSome → ∀ a ∈ s.mask, (x.mem.points a.val).There) ∧ (p ∈ x.mine → match s.kind with
    | .Input _ => ∀ a ∈ s.out.toList ++ s.mask.toList, (x.mem.values a.val).There
    | _ => (∀ a ∈ s.mask, (x.mem.points a.val).There) ∧ (s.form = none → (x.mem.handed p).There))
/-- Steps 1 to 3 of Algorithm 2: the part of a place before its pad. -/
def part (p : ℕ) : Vec :=
  let s := step x.plan p
  match s.kind with
  | .Input _ => (s.out.elim .none fun a => x.mem.values a.val).sub (s.mask.elim .none fun a => x.mem.values a.val)
  | .Note _ | .Sum | .Cut _ => x.mem.handed p
  | _ => s.parts.val.foldl (fun v a => v.add (further x.plan x.mem.points s x.me a.val)) (term x.plan x.mem.points s (x.mem.handed p) x.me)
/-- Step 4 for one other holder l: the stream t gives one vector for each place that l sends too, within its first 2^56 bytes. -/
def padded (t : Tape) (l : ℕ) (plus : Bool) : List Step → List Vec → ℕ → Option (List Vec)
  | s :: rest, v :: more, i =>
    if Sends s l then ((nextVec t i s.ring s.count.val).filter (·.2 ≤ 2 ^ 56)).bind fun a =>
      (padded t l plus rest more a.2).map (v.move plus a.1 :: ·)
    else (padded t l plus rest more i).map (v :: ·)
  | _, _, _ => some []
/-- The bytes of a padded part. -/
def written (P : Plan) (s : Step) (v : Vec) : Bytes := match s.kind with
  | .Cut c => pack 1 (voids c (v.qs.map ZMod.val)) ++ pack c.bits.val (cells c (v.qs.map ZMod.val))
  | _ => encode (deg P) s.ring v
def round : Halts (Move Bytes) := do
  let r := x.done + 1
  let steps := x.mine.map (step x.plan)
  need ((∀ p ∈ places x.plan r, Sends (step x.plan p) x.me → ∀ f ∈ (step x.plan p).form,
    ∀ w ∈ reads f ++ dotWires (step x.plan p) ++ nats (step x.plan p).parts.val, (x.mem.points w).There) ∧
    x.mem.stars.length < 2 ^ 57)
  if ∃ p ∈ places x.plan r, ¬ x.Owed p then pure (.error .Order, x) else do
    let parts ← draws (((listed (preparers x.plan)).erase x.me).foldlM (init := x.mine.map x.part) fun v l =>
      padded (padTape k l "seed-engine/pad" (le 2 r ++ x.g)) l (x.me < l) steps v 0)
    if CoversDraw k r x.g (bundle x.plan r .Residue) ∧ CoversDrawS k r x.g (bundle x.plan r .Short) then
      let out := bundles k x.plan x.mem r x.g ++ ringBundleBytes k x.plan x.mem r x.g ++ (List.zipWith (written x.plan) steps parts).flatten
      pure (.ok out, { x with mem.handed := fun p => if p ∈ x.mine then .none else x.mem.handed p, lists := ownLists x.plan r x.me out
                              mem.stars := x.mem.stars ++ steps.flatMap (keptStar x.mem.points) ++ packedStars x.plan x.mem r })
    else .error .dry
/-- Step 2 of Algorithm 7: the seal on the message of the next round, and the tags of a guard. -/
def «seal» (out : Bytes) : Bytes × Party :=
  let r := x.done + 1
  let tags := tagsIn k r x.g (guards x.plan)
  ((if (sealers x.plan r).testBit x.me then underSeal (guards x.plan) r x.me x.g tags out else out) ++
      if (guards x.plan).testBit x.me then tagsOut k r x.g (sealers x.plan r) else [],
    if (listers x.plan r).testBit x.me then { x with sum := tagSum tags } else x)
def sealedRound : Halts (Move Bytes) := (fun b => match b.1 with
  | .ok out => (.ok (b.2.seal k out).1, (b.2.seal k out).2)
  | .error _ => b) <$> x.round k

/-! ## Verdict -/
/-- The tested wires of a ring, slot by slot. The gap of the ties comes last. -/
def testedIn (c : Folds × Check.Claimed) : Vec :=
  let rows := Check.tested x.plan c.1 x.mem c.2
  let n := c.1.tested.val - 1
  match x.link with
  | some y =>
    let beside {R : Type} (l : List R) (gap : ℕ → R) := (List.range (1 + c.1.further.val.length)).flatMap fun s => (l.drop (n * s)).take n ++ [gap s]
    if ∃ t, GapIn x.plan c.1.ring t then
      if c.1.ring = .P26 then .p26 (beside rows.ts (gapOfP x.plan y x.mem)) else .f (beside rows.fs (gapOf x.plan y x.mem))
    else rows
  | none => rows
/-- The sum over the slots s of L_{j,s} times the blinds of the target with this rank times the tested wires. -/
def blinded (rank : ℕ) (c : Folds × Check.Claimed) : Vec :=
  let n := c.1.tested.val
  let blinds (s : ℕ) := x.mem.points (nats (c.1.blinds :: c.1.further.val))[s]!
  let slots := Finset.range (1 + c.1.further.val.length)
  let w (s : ℕ) := weightsAt x.plan.terms (preparers x.plan) x.me s
  let sum {R : Type} [CommRing R] (read : Vec → List R) (weight : ℕ → R) : List R :=
    [∑ s ∈ slots, dot ((read (blinds s)).drop (n * rank)) (((read (x.testedIn c)).drop (n * s)).take n) * weight s]
  match c.1.ring with
  | .K => .k (sum Vec.ks fun s => (w s).k)
  | .L b => .two b.val (sum (Vec.ls b.val) fun s => (w s).l b.val)
  | .Six => .six (sum Vec.sixes fun s => inSix (w s).p)
  | .P26 => .p26 (sum Vec.ts fun s => inP (w s).s)
  | .Large6 => .large6 (sum Vec.large6s fun s => Large.inSix (w s).g)
  | _ => .f (sum Vec.fs fun s => inF (w s).q)
/-- The bytes of m^v_j for the target v with this rank. -/
def toTarget (rank : ℕ) : Option Bytes :=
  let v := (allTargets x.plan)[rank]!
  (covered k (checkRings x.plan) v x.g ((listed (preparers x.plan ||| 2 ^ v)).erase x.me)
    (if x.Prepares then (x.plan.folds.val.zip x.claims).map (x.blinded rank) else (checkRings x.plan).map (.zero · 1))).map fun l =>
      (List.zipWith (encode (deg x.plan)) (checkRings x.plan) l).flatten
/-- Steps 1 and 2 of Algorithm 5. -/
def verdict : Halts (Move Bytes) := do
  let x := if x.Prepares then { x with mem := drawn aes x.plan k .Blind x.rid x.mem } else x
  need (x.Prepares → x.claims.length = x.plan.folds.val.length ∧ (∀ y ∈ x.link, GapNeeds x.plan y x.mem) ∧
    x.link.isSome = x.plan.link.isSome ∧ ∀ f ∈ x.plan.folds.val, x.plan.weighed.val + f.blocks.val.length ≤ x.done ∧
      Check.OpenThere x.plan f x.mem ∧ ∀ w ∈ f.blinds :: f.further.val, (x.mem.points w.val).There)
  let out ← draws (((ranks x.plan).filter fun v => x.Prepares ∧ holder x.plan v ≠ x.me).mapM (x.toTarget k))
  let kept ← draws (x.toTarget k ((allTargets x.plan).idxOf x.me))
  pure (.ok out.flatten, { x with kept, claims := [], link := none, mem.stars := [] })
/-- The message of the next round, or of Verdict. The points that are read no more are dropped. -/
def message : Halts (Move Bytes) :=
  if ¬ x.On k then pure (.error .Order, x) else do
    let a ← if x.stage = .Prepared then pure (.ok (), x) else x.prepare
    match a.1 with
    | .error e => pure (.error e, a.2)
    | .ok _ => do
      let b ← if x.done = rounds x.plan then a.2.verdict aes k else a.2.sealedRound k
      pure (b.1, { b.2 with stage := if x.done = rounds x.plan then .Verdict else .Sent
                            mem.points := fun w => if w ∈ dropsAt x.plan x.done then .none else b.2.mem.points w })
def send : Halts (Move Bytes) := ends <$> x.message aes k
/-- Step 3 of Algorithm 5. The wires of the link and the check are erased. -/
def finish (reply : Bytes) : Move Bytes :=
  let erase (v : ℕ → Vec) (w : ℕ) : Vec := if x.plan.own_wires.val ≤ w then .none else v w
  ends (if x.stage ≠ .Verdict then .error .Order else if reply.length ≠ x.kept.length then .error .Malformed else
    match negated (checkRings x.plan) reply with
    | none => .error .Malformed
    | some b => if b = x.kept then .ok x.g else .error .Test,
    { x with stage := .Passed, kept := [], mem.points := erase x.mem.points, mem.values := erase x.mem.values })

/-! ## The caller's part -/
/-- A reply was taken last, that of this round or an earlier one. -/
def Until (r : ℕ) : Prop := (x.stage = .Ready ∨ x.stage = .Prepared) ∧ x.done ≤ r
def MayGive (w : ℕ) (ring : Ring) (count : ℕ) : Prop :=
  IsWire x.plan w ring count ∧ (node x.plan w).op = .Given ∧ x.Until (node x.plan w).ready.val
def MayShow (p count : ℕ) : Prop := IsShown x.plan p .Bit count ∧ (shown x.plan p).given ∧ x.Until (shown x.plan p).ready.val
def MayPick (p count : ℕ) : Prop := p < x.plan.publics.val.length ∧ IsPicks (shown x.plan p) ∧ (shown x.plan p).count.val = count ∧
  x.Until (shown x.plan p).ready.val
def MayEnter (w : ℕ) (ring : Ring) (count : ℕ) : Prop :=
  IsWire x.plan w ring count ∧ Knows x.plan w x.me ∧ match (node x.plan w).op with
  | .Given | .OfSet _ => x.Until (node x.plan w).ready.val
  | .Shown => 1 ≤ (node x.plan w).ready.val ∧ x.Until ((node x.plan w).ready.val - 1)
  | _ => False
def MayHand (p : ℕ) (ring : Ring) (count : ℕ) : Prop :=
  let s := step x.plan p
  p < x.plan.steps.val.length ∧ s.ring = ring ∧ s.count.val = count ∧ x.Until (s.round.val - 1) ∧ match s.kind with
  | .Note _ | .Sum | .Cut _ | .Loose _ => True
  | _ => False
def MayWeigh (i : ℕ) (l : List (List ℕ)) : Prop := x.Until x.done ∧ AtLink x.plan 1 x.done ∧ i < x.plan.factors.val.length ∧
  l.length = 9 ∧ ∀ a ∈ l, a.length = (x.plan.factors.val[i]!).val ∧ ∀ b ∈ a, b < q
def give (w : ℕ) (v : Vec) : Party := { x with mem.points := update x.mem.points w v }
def «show» (p : ℕ) (v : Vec) : Party := { x with mem.publics := update x.mem.publics p v }
def enter (w : ℕ) (v : Vec) : Party := { x with mem.values := update x.mem.values w v }
def hand (p : ℕ) (v : Vec) : Party := { x with mem.handed := update x.mem.handed p v }
def giveFactors (i : ℕ) (l : List (List ℕ)) : Party := { x with link := x.link.map fun y => { y with factors := y.factors.set i l } }
end Party

/-! ## Claims -/
abbrev Same (a : alloc.vec.Vec U8) (b : Bytes) : Prop := bytes a.val = b

/-- start returns on all requests, with the message of Join. -/
def Joins : Prop := Words64 → ∀ k s q (held : Slice U8) P, Either k → RunOk P → q.body.val.length < 2 ^ 32 →
  run.Run.start k s q held P ⦃ o => Matches (fun a b => Runs a.1 b.1 ∧ Same a.2 b.2) o (start k s q (bytes held.val) P) ⦄

/-- take reads all bytes as the machine does. -/
def TakesReplies : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ r x k (reply : Slice U8) e x', RunOk x.plan → Runs r x → Either k →
  x.take aes k (bytes reply.val) = .ok (e, x') → run.Run.take r k reply ⦃ o r' => Matches (fun _ _ => True) o e ∧ Runs r' x' ⦄

/-- On all replies the chain reads the very bytes from which the target takes its vectors, apart from those of loose places. -/
def ChainsEntries : Prop := ∀ x : Party, Plain x.plan → x.me < 32 → x.done < rounds x.plan → ∀ reply, let l := places x.plan (x.done + 1)
  rebuilt x.plan (x.done + 1) x.me reply x.lists =
    (List.range l.length).flatMap fun i => if IsLoose (step x.plan l[i]!) then [] else x.entry reply i

/-- settle, finish and stop. -/
def Finishes : Prop := Words64 → ∀ r x, RunOk x.plan → Runs r x →
  run.Run.settle r ⦃ o r' => Matches (fun _ _ => True) o x.settle.1 ∧ Runs r' x.settle.2 ⦄ ∧ run.Run.stop r ⦃ r' => Runs r' x.stop ⦄ ∧
  ∀ reply : Slice U8, run.Run.finish r reply ⦃ o r' =>
    Matches (fun a b => bytes a.val = b) o (x.finish (bytes reply.val)).1 ∧ Runs r' (x.finish (bytes reply.val)).2 ⦄

/-- send gives the message of the machine. -/
def SendsMessages : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ r x k e x', RunOk x.plan → Runs r x → Either k →
  x.send aes k = .ok (e, x') → run.Run.send r k ⦃ o r' => Matches Same o e ∧ Runs r' x' ⦄

/-- The calls that give values return if the caller keeps its duties. Fill bits are cleared, and so are the bits that are not held. -/
abbrev GiftsOn (r : run.Run) (x : Party) : Prop := ∀ (i : Usize) c, let m := deg x.plan
  (∀ l : alloc.vec.Vec U64,
    (x.MayGive i.val .Bit c → l.val.length = m * ((c + 63) / 64) →
      run.Run.give_bits r i l ⦃ r' => Runs r' (x.give i.val (.k (lanesOf m m c l.val))) ⦄) ∧
    (l.val.length = (c + 63) / 64 →
      (x.MayShow i.val c → run.Run.give_public r i l ⦃ r' => Runs r' (x.show i.val (.k (lanesOf m 1 c l.val))) ⦄) ∧
      (x.MayEnter i.val .Bit c → run.Run.enter_bits r i l ⦃ r' => Runs r' (x.enter i.val (.k (lanesOf m 1 c l.val))) ⦄)) ∧
    (∀ n, x.MayGive i.val (.Z n) c → l.val.length = m * c → let h := held x.plan n.val
      run.Run.give_wide r i l ⦃ r' => Runs r' (x.give i.val (.two h (pointsZ m h m c l.val))) ⦄) ∧
    (x.MayGive i.val .P c → l.val.length = c → RedP l.val →
      run.Run.give_primes r i l ⦃ r' => Runs r' (x.give i.val (.big (l.val.map resP))) ⦄) ∧
    (x.MayGive i.val .Large c → l.val.length = c → Large.RedP l.val →
      run.Run.give_large r i l ⦃ r' => Runs r' (x.give i.val (.large (l.val.map Large.resP))) ⦄)) ∧
  (∀ l : alloc.vec.Vec U32, l.val.length = c → Red l.val →
    (x.MayGive i.val .Residue c → run.Run.give_residues r i l ⦃ r' => Runs r' (x.give i.val (.q (l.val.map res))) ⦄) ∧
    (x.MayEnter i.val .Residue c → run.Run.enter_residues r i l ⦃ r' => Runs r' (x.enter i.val (.q (l.val.map res))) ⦄) ∧
    (x.MayHand i.val .Residue c → run.Run.hand_residues r i l ⦃ r' => Runs r' (x.hand i.val (.q (l.val.map res))) ⦄)) ∧
  (∀ l : alloc.vec.Vec U32, l.val.length = c →
    (x.MayGive i.val .Short c → RedS l.val → run.Run.give_residues r i l ⦃ r' => Runs r' (x.give i.val (.ten (l.val.map resS))) ⦄) ∧
    (x.MayPick i.val c → run.Run.give_picks r i l ⦃ r' => Runs r' (x.show i.val (.lanes (nats l.val))) ⦄)) ∧
  (∀ l : alloc.vec.Vec fp.P, l.val.length = c → RedPs l.val → x.MayGive i.val .P26 c →
    run.Run.give_p r i l ⦃ r' => Runs r' (x.give i.val (.p26 (elsP l.val))) ⦄) ∧
  (∀ l : alloc.vec.Vec k.K, l.val.length = c →
    (x.MayGive i.val .K c → run.Run.give_k r i l ⦃ r' => Runs r' (x.give i.val (.k (elsK l.val))) ⦄) ∧
    (x.MayHand i.val .K c → run.Run.hand_k r i l ⦃ r' => Runs r' (x.hand i.val (.k (elsK l.val))) ⦄)) ∧
  (∀ l : alloc.vec.Vec fq.F, l.val.length = c → RedF l.val →
    (x.MayGive i.val .F c → run.Run.give_f r i l ⦃ r' => Runs r' (x.give i.val (.f (elsF l.val))) ⦄) ∧
    (x.MayHand i.val .F c → run.Run.hand_f r i l ⦃ r' => Runs r' (x.hand i.val (.f (elsF l.val))) ⦄)) ∧
  ∀ l : alloc.vec.Vec (alloc.vec.Vec U32), let a := l.val.map (nats ·.val)
    x.MayWeigh i.val a → run.Run.give_factors r (.Given i) l ⦃ r' => Runs r' (x.giveFactors i.val a) ⦄
def TakesGifts : Prop := Words64 → ∀ r x, RunOk x.plan → Runs r x → GiftsOn r x

/-- The words, residues or elements of a vector, or an empty list if it is not there or lies in another ring. -/
def AsBits (m planes : ℕ) (ring : Ring) (count : ℕ) (v : Vec) (l : Slice U64) : Prop :=
  if ring = .Bit ∧ v.There then Planes m planes count l.val v.ks else l.val = []
def AsK (ring : Ring) (v : Vec) (l : Slice k.K) : Prop := elsK l.val = if ring = .K then v.ks else []
def AsF (v : Vec) (l : Slice fq.F) : Prop := RedF l.val ∧ elsF l.val = v.fs
def AsP (v : Vec) (l : Slice fp.P) : Prop := RedPs l.val ∧ elsP l.val = v.ts
/-- The calls that read the state. -/
abbrev TellsOn (r : run.Run) (x : Party) : Prop := let P := x.plan
  run.Run.impl.rid r ⦃ d => bytes d.val = x.rid ⦄ ∧ run.Run.impl.plan r ⦃ p => p = P ⦄ ∧ run.Run.impl.done r ⦃ d => d.val = x.done ⦄ ∧
  run.Run.waits_for_verdict r ⦃ b => (b = true ↔ x.stage = .Verdict) ⦄ ∧ ∀ i : Usize,
  (i.val < P.nodes.val.length → let n := node P i.val
    run.Run.bits r i ⦃ AsBits (deg P) (deg P) n.ring n.count.val (x.mem.points i.val) ⦄ ∧
    run.Run.known_bits r i ⦃ AsBits (deg P) 1 n.ring n.count.val (x.mem.values i.val) ⦄ ∧
    run.Run.residues r i ⦃ AsResidues (x.mem.points i.val) ⦄ ∧ run.Run.known_residues r i ⦃ AsResidues (x.mem.values i.val) ⦄ ∧
    run.Run.k r i ⦃ AsK n.ring (x.mem.points i.val) ⦄ ∧ run.Run.known_k r i ⦃ AsK n.ring (x.mem.values i.val) ⦄ ∧
    run.Run.f r i ⦃ AsF (x.mem.points i.val) ⦄ ∧ run.Run.known_f r i ⦃ AsF (x.mem.values i.val) ⦄ ∧
    run.Run.wide r i ⦃ AsWide (deg P) (deg P) n.count.val (x.mem.points i.val) n.ring ⦄ ∧ run.Run.p r i ⦃ AsP (x.mem.points i.val) ⦄) ∧
  (i.val < P.publics.val.length →
    run.Run.public_bits r i ⦃ AsBits (deg P) 1 (shown P i.val).ring (shown P i.val).count.val (x.mem.publics i.val) ⦄ ∧
    run.Run.public_residues r i ⦃ AsResidues (x.mem.publics i.val) ⦄ ∧
    run.Run.public_wide r i ⦃ AsWide (deg P) 1 (shown P i.val).count.val (x.mem.publics i.val) (shown P i.val).ring ⦄) ∧
  (i.val < P.steps.val.length → let s := step P i.val
    let v := if s.kind = .Loose r.me ∧ s.round.val ≤ x.done then x.mem.handed i.val else .none
    run.Run.private_k r i ⦃ AsK s.ring v ⦄ ∧ run.Run.private_f r i ⦃ AsF v ⦄ ∧ ∀ a : Usize, a.val < P.terms.slots.val →
      run.Run.slot_factor r i a ⦃ y => elK y = weightE P.terms s.senders.val x.me a.val * Ring.inverse (weightE P.terms s.senders.val x.me 0) ⦄) ∧
  run.Run.weights r i ⦃ l => l.val.map (nats ·.val) = x.link.elim [] (·.weights.getD i.val []) ⦄
def Tells : Prop := Words64 → ∀ r x, RunOk x.plan → Runs r x → TellsOn r x

end Refine.SeedEngine.Batch
