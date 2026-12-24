import Refine.Yedoma.Statement.Facts
import Refine.Yedoma.Statement.Pool
import Rust.YedomaEngine.Funs.Coordinator
/-! # What the coordinator keeps on items, and how it plans a batch

Section 7 of specs/yedoma.md from the coordinator's side. Nothing here is secret, and nothing calls the engine. The
specification leaves the choice of a batch to the coordinator. So the planning here is that of the code, and PlansFit says what it meets. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Classical
open _root_.seed_engine (Abort name.Request)
open Refine.SeedEngine (xorBytes)
open Common (Bytes)
open profile (Kind)

/-- A part K, or a free part F, with the slot of its bits. -/
structure Known where («name» : Name) (origin : Origin) (kind : Kind) (new : New) (bits : ℕ) (state : Pool.State)
/-- An attempt that is ready, with the name of its K. -/
structure Ready where («name» kept : Name) (facts : Facts)
/-- What signing has used. -/
structure Used where (runs started kept gates bands released void : ℕ)
/-- The sets; parts, gates and ready attempts, the next ones last; names that some preparers should drop, and how many of them the
last call for salts listed; the batch that ended last; μ and the digest of the message; the run whose approval serves; the turn of the
next class; the attempts of a run; whether batches make parts ahead; and the counts. -/
structure Books where
  (preparers online approvers : U32) (parts : List Known) (gates : List Name) (ready : List Ready)
  (stale : List (Name × U32)) (asked : ℕ) (ended : Option (Tag × Order)) (message : Option (Tag × Tag)) (approved : Option Tag)
  (turn atOnce : ℕ) (ahead : Bool) (counts : Used)
instance : Inhabited Known := ⟨⟨⟨tagOf [], 0⟩, ⟨tagOf [], 0, 0#u32, 0#u32⟩, .Low, default, 0, .free⟩⟩
def Known.of (x : coordinator.Known) : Known := ⟨.of x.name, .of x.origin, x.kind, .of x.new, x.bits.val, .of x.state⟩
def Ready.of (x : coordinator.Ready) : Ready := ⟨.of x.name, .of x.kept, .of x.facts⟩
def Used.of (x : coordinator.Counts) : Used :=
  ⟨x.runs.val, x.started.val, x.kept.val, x.gates.val, x.bands.val, x.released.val, x.void.val⟩
def Books.of [Engine] (c : coordinator.Coordinator) : Books :=
  ⟨c.preparers, c.online, c.approvers, c.parts.val.map .of, c.gates.val.map .of, c.ready.val.map .of,
    c.stale.val.map fun x => (.of x.1, x.2), c.asked.val, c.ended.map fun x => (x.1, .of x.2), c.message, c.approved, c.turn.val,
    c.at_once.val, c.ahead, .of c.counts⟩

/-! ## Shares of the classes -/
namespace Planning
/-- The class with the least load, the first from turn on. -/
def least (load : List ℕ) (turn : ℕ) : ℕ := (List.range load.length).foldl (init := turn % load.length) fun out i =>
  if load[(turn + i) % load.length]! < load[out]! then (turn + i) % load.length else out
/-- k times, the class with the least entry in left gains one there and in new. It gives new and the next turn. -/
def fill : ℕ → List ℕ → List ℕ → ℕ → List ℕ × ℕ
  | 0, _, new, turn => (new, turn)
  | k + 1, left, new, turn => let c := least left turn; fill k (left.modify c (· + 1)) (new.modify c (· + 1)) (c + 1)
/-- The least multiple of step that is not under n. -/
def whole (n step : ℕ) : ℕ := upTo n step * step
variable (p : Profile) (size : ℕ) (kept fresh : List (List ℕ)) (ahead : Bool)
/-- The classes of parts that go together are the turns of leaders, or else the slots. -/
def classes : ℕ := if 0 < p.leaders then p.m else p.slots
def classOf (x : New) : ℕ := if 0 < p.leaders then x.turn else x.slot
def inClass (c : ℕ) : New := if 0 < p.leaders then ⟨c, 0⟩ else ⟨0, c⟩
/-- The attempts that each class can serve from its free parts, up to most for a class and size in all. -/
def served (most : ℕ) : List ℕ := (List.range kept.length).foldl (init := []) fun load c =>
  load ++ [min (min (if ahead then min kept[c]!.length fresh[c]!.length else kept[c]!.length) most) (size - load.sum)]
/-- The attempts of each class. With ahead, attempts take free parts only. -/
def loads (turn : ℕ) : List ℕ × ℕ :=
  let load := served size kept fresh ahead (if 0 < p.leaders then size else size / p.slots)
  if ahead then (if 0 < p.leaders then load else .replicate (classes p) load[least load 0]!, turn)
  else fill (size - load.sum) load load turn
/-- The new parts K (k = 1) or F (k = 0) of each class. Parts for later fill the slots evenly, and go where few are left. -/
def partsFor (load : List ℕ) (free : List (List ℕ)) (k turn : ℕ) : List ℕ × ℕ :=
  let new := List.zipWith (· - ·.length) load free
  let left := List.zipWith (fun l f => f.length - l) load free
  let goal := if ahead then size + k * load.length - (left.sum + k * (load.map (2 * · / 3)).sum) else new.sum
  fill (min (whole goal p.slots) (64 / p.slots * p.slots) - new.sum) left new turn
structure Shares where (load kept fresh : List ℕ) (turn : ℕ)
def shares (turn : ℕ) : Shares :=
  let a := loads p size kept fresh ahead turn
  let b := partsFor p size ahead a.1 kept 1 a.2
  let c := partsFor p size ahead a.1 fresh 0 b.2
  ⟨a.1, b.1, c.1, c.2⟩
end Planning

namespace Books
open Planning
variable (p : Profile) (B : Books)
/-- T preparers are online, and n_S of these approve. -/
def Admits (preparers online approvers : U32) : Prop :=
  card online = p.t ∧ card approvers = p.approvers ∧ online &&& ~~~preparers = 0#u32 ∧ approvers &&& ~~~online = 0#u32
def empty (preparers online approvers : U32) : Books :=
  ⟨preparers, online, approvers, [], [], [], [], 0, none, none, none, 0, 1, false, ⟨0, 0, 0, 0, 0, 0, 0⟩⟩
/-- The call for salts lists, for each preparer, the names that it should drop among the first 4,096. -/
def ask : List Bytes × Books :=
  let n := min B.stale.length 4096
  ((listed B.preparers).map fun j => ((B.stale.take n).filter (·.2.val.testBit j)).flatMap (·.1.short), { B with asked := n, ended := none })

/-! ## The order of a batch -/
/-- The places of the free parts of a kind, class by class. -/
def free (k : Kind) : List (List ℕ) := (List.range (classes p)).map fun c =>
  (List.range B.parts.length).filter fun i => B.parts[i]!.kind = k ∧ B.parts[i]!.state = .free ∧ classOf p B.parts[i]!.new = c
/-- Part i of class c: a free part, or else a new one, where made counts the new parts of each class. -/
def pick (free : List (List ℕ)) (made : List ℕ) (c i : ℕ) : Named :=
  (free[c]!)[i]?.elim (.new ((made.take c).sum + i - free[c]!.length)) fun j => .carried B.parts[j]!.name
/-- The parts and attempts of a batch of this size. The free parts that it carries are locked. -/
def plan (size : ℕ) : Order × Books :=
  let K := B.free p .Kept
  let F := B.free p .Fresh
  let first := shares p size K F B.ahead B.turn
  let s := if first.load.sum + first.kept.sum + first.fresh.sum = 0 then shares p size K F false first.turn else first
  let all := List.range (classes p)
  let used := all.flatMap fun c => K[c]!.take s.load[c]! ++ F[c]!.take s.load[c]!
  (⟨if p.fixed ∧ p.t < p.m then B.online else 0#u32, all.flatMap fun c => .replicate s.kept[c]! (inClass p c),
      all.flatMap fun c => .replicate s.fresh[c]! (inClass p c),
      all.flatMap fun c => (List.range s.load[c]!).map fun i => (B.pick K s.kept c i, B.pick F s.fresh c i), 0⟩,
    { B with turn := s.turn, parts := B.parts.mapIdx fun j x => if j ∈ used then { x with state := .locked } else x })
/-- The order that brings the ready attempts up to this many, in whole slots, with gates for a third or a quarter of them and some more.
busy tells that a batch is in work. Order if the ready attempts and the size of the batch pass 1,024. -/
def order (busy : Bool) (attempts : ℕ) (salts : List Bytes) : Except Abort Order × Books :=
  let lacking := attempts - B.ready.length
  let size := whole (max lacking 1) p.slots
  if busy ∨ attempts = 0 ∨ 64 < lacking ∨ 64 < size ∨ 1024 < B.ready.length + size then (.error .Order, B)
  else if (∃ s ∈ salts, s.length ≠ 64) ∨ salts.length ≠ p.m then (.error .Malformed, B) else
  let (o, B) := plan p { B with stale := B.stale.drop B.asked, asked := 0 } size
  let all := B.ready.length + o.attempts.length
  let share := if p.flat ∧ ¬ p.fixed then 3 else 4
  (.ok { o with gates := min (upTo all share + all / (3 * share) - B.gates.length) 64 }, B)
/-- The request of the engine that carries an order. -/
def call (kid setup : Tag) (o : Order) (salts : List Bytes) : name.Request :=
  ⟨kid, setup, B.preparers, 0#u32, vec (unbytes o.bytes), vec (salts.map tagOf)⟩
/-- The place of the part with this name, and what all know of the carried parts of an order. -/
def find (x : Name) : Option ℕ := lastWith (·.name = x) B.parts
def carried (o : Order) : List (Origin × New) := o.carried.filterMap fun x => (B.find x.1).map fun i => (B.parts[i]!.origin, B.parts[i]!.new)

/-! ## The end of a batch -/
/-- The new parts of a kind that give an output, as locked. -/
def made (o : Order) (s : Outcomes) (k : Kind) (good : List Bool) : List Known :=
  ((o.news k).zipIdx.filter (good[·.2]!)).map fun x =>
    ⟨⟨s.digest, o.index k x.2⟩, ⟨s.rid, o.index k x.2, B.preparers, o.online⟩, k, x.1, p.bitSlot x.2 (o.news k).length, .locked⟩
def mark (i : ℕ) (s : Pool.State) : Books := { B with parts := B.parts.modify i ({ · with state := s }) }
/-- Attempt k takes its F out and binds its K, or is void. -/
def bind (o : Order) (s : Outcomes) (k : ℕ) : Option Ready × Books :=
  let y : Name := ⟨s.digest, o.index .Low k⟩
  let first := o.nameOf s.digest (o.attempts[k]!.1, .Kept)
  let f := B.find (o.nameOf s.digest (o.attempts[k]!.2, .Fresh))
  let C : Books := f.elim B fun i => { B with parts := swapOut B.parts i }
  match s.attempts[k]!, f, C.find first with
  | true, some i, some j =>
    let kept := C.parts[j]!
    let fresh := B.parts[i]!
    (some ⟨y, first, s.rid, [y.index, kept.name.index, fresh.name.index], [p.bitSlot k o.attempts.length, kept.bits, fresh.bits],
      kept.new.slot, fresh.new.slot⟩, C.mark j (.bound y))
  | _, _, _ => (none, C)
def bindAll (o : Order) (s : Outcomes) : List Ready × Books := (List.range o.attempts.length).foldl (init := ([], B)) fun (out, B) k =>
  match bind p B o s k with
  | (some r, B) => (out ++ [r], B)
  | (none, B) => (out, { B with counts.void := B.counts.void + 1 })
/-- The pass of a batch. Its attempts and gates go before the older ones, which are used first, and locked parts become free. -/
def pass (o : Order) (s : Outcomes) : Books :=
  let (ready, B) := bindAll p { B with parts := B.parts ++ B.made p o s .Kept s.kept ++ B.made p o s .Fresh s.fresh } o s
  { B with ready := ready.reverse ++ B.ready, ended := some (s.digest, o)
           parts := B.parts.map fun x => if x.state = .locked then { x with state := .free } else x
           gates := ((List.range o.gates).map fun i => ⟨s.digest, o.gate i⟩).reverse ++ B.gates }
/-- A part, a gate or a ready attempt of the batch with this last digest is known. -/
def Knows (g : Tag) : Prop := ∃ x ∈ B.parts.map (·.name) ++ B.gates ++ B.ready.map (·.name), x.batch = g
/-- A failure drops the locked parts. It takes back the pass of the batch that ended last, with all that this batch names. -/
def fail : Books :=
  let old (x : Name) : Prop := ∀ e ∈ B.ended, x.batch ≠ e.1
  let lost (x : Known) : Prop := x.state = .locked ∨ ∃ e ∈ B.ended, (x.name, x.kind) ∈ e.2.carried
  let names := B.ended.elim [] fun e => (List.range (e.2.gate e.2.gates)).map fun i => (⟨e.1, i⟩ : Name)
  { B with ended := none, stale := B.stale ++ (names ++ (B.parts.filter lost).map (·.name)).map (·, B.preparers)
           parts := B.parts.filter fun x => ¬ lost x ∧ old x.name, gates := B.gates.filter old, ready := B.ready.filter (old ·.name) }
def discard : Books := { B with parts := [], gates := [], ready := [], stale := [], asked := 0, ended := none, message := none, approved := none }

/-! ## Runs -/
/-- A part K of a run that closes is freed, or taken out and listed as gone. -/
def release (fault : Bool) (a : Books × List Name) (x : Name) : Books × List Name := (a.1.find x).elim a fun i =>
  if fault ∨ a.1.parts[i]!.state = .spent then ({ a.1 with parts := swapOut a.1.parts i }, a.2 ++ [x]) else (a.1.mark i .free, a.2)
/-- A run closes. After a fault all preparers drop what it names, and else those that were offline drop what it has used. -/
def close (r : Request) (kept : List Name) (spent : U32) (fault : Bool) : Books :=
  let told := if fault then B.preparers else B.preparers &&& ~~~r.online
  let (B, gone) := kept.foldl (release fault) (B, r.attempts)
  let used (g : Name × ℕ) : Prop := fault ∨ spent.val.testBit g.2
  let gone := gone ++ (r.gates.zipIdx.filter used).map (·.1)
  { B with gates := B.gates ++ (r.gates.zipIdx.filter (¬ used ·)).map (·.1), approved := if fault then none else B.approved
           stale := B.stale ++ if told = 0#u32 then [] else gone.map (·, told) }
/-- The attempts and gates of the next run: up to 16 attempts, and a second gate if the first attempt closes at the count. -/
def wanted : ℕ := min (min (max B.atOnce 1) 16) B.ready.length
def gated : ℕ := min (min B.gates.length B.wanted) 2
def next : List Ready := (B.ready.drop (B.ready.length - B.wanted)).reverse
def request (m : Tag × Tag) : Request :=
  ⟨B.online, B.approvers, m.1, m.2, B.approved, B.next.map (·.name), B.gates.drop (B.gates.length - B.gated)⟩
def taken : Books := { B with ready := B.ready.take (B.ready.length - B.wanted), gates := B.gates.take (B.gates.length - B.gated) }
/-- The parts with this name are spent. -/
def spend (x : Name) : Books :=
  { B with parts := B.parts.map fun y => if y.name = x then { y with state := .spent } else y
           counts.kept := B.counts.kept + B.parts.countP (·.name = x) }
end Books

/-- The sums of the MACs of approval. An approver sends one MAC for each other online party, and a helper none. -/
def macSums (r : Request) (answers : List Bytes) : Except Abort (List Bytes) :=
  let all := listed r.online
  if answers.length = all.length ∧
      ∀ j < all.length, answers[j]!.length = if r.approvers.val.testBit all[j]! then 32 * (all.length - 1) else 0 then
    .ok ((List.range all.length).map fun v => ((List.range all.length).filter fun j => j ≠ v ∧ answers[j]! ≠ []).foldl
      (fun sum j => xorBytes sum ((answers[j]!.drop (32 * if j < v then v - 1 else v)).take 32)) (.replicate 32 0))
  else .error .Malformed

/-! ## What the books keep -/
/-- The turn and slot lie in a class. -/
def New.Fits (p : Profile) (x : New) : Prop := if 0 < p.leaders then x.turn < p.m ∧ x.slot = 0 else x.turn = 0 ∧ x.slot < p.slots
def Ready.Fits (p : Profile) (r : Ready) : Prop := r.facts.Fits p
/-- Counts and numbers lie in range, as in a formed order, whose parts also differ. -/
structure Order.Sized (o : Order) (p : Profile) : Prop where
  counts : o.kept.length ≤ 64 ∧ o.fresh.length ≤ 64 ∧ o.attempts.length ≤ 64 ∧ o.gates ≤ 64
  new : ∀ x ∈ o.kept ++ o.fresh, x.Fits p
  range : ∀ x ∈ o.named, match x.1 with | .new i => i < (o.news x.2).length | .carried y => y.index < 256
structure Books.Sound (p : Profile) (B : Books) : Prop where
  sets : card B.preparers = p.m ∧ B.preparers.val < 2 ^ p.n ∧ Books.Admits p B.preparers B.online B.approvers
  numbers : B.asked ≤ B.stale.length ∧ B.turn ≤ 32
  parts : ∀ x ∈ B.parts, x.new.Fits p ∧ x.bits < p.slots ∧ x.name.index < 256
  ready : ∀ r ∈ B.ready, r.Fits p
  ended : ∀ e ∈ B.ended, e.2.Sized p
/-- The names of parts differ. -/
def Books.Apart (B : Books) : Prop := (B.parts.map (·.name)).Nodup
/-- The names in all lists, and the greatest count. B' adds at most k to both. -/
def Books.size (B : Books) : ℕ := B.parts.length + B.gates.length + B.ready.length + B.stale.length
def Used.top (n : Used) : ℕ := [n.runs, n.started, n.kept, n.gates, n.bands, n.released, n.void].foldr max 0
def Books.Adds (B B' : Books) (k : ℕ) : Prop := B'.size ≤ B.size + k ∧ B'.counts.top ≤ B.counts.top + k
/-- Lists and counts lie under their caps. -/
def Books.Small (B : Books) : Prop :=
  (∀ n ∈ [B.parts.length, B.gates.length, B.ready.length, B.stale.length], n < 2 ^ 48) ∧
  ∀ n ∈ [B.counts.runs, B.counts.started, B.counts.kept, B.counts.gates, B.counts.bands, B.counts.released, B.counts.void], n < 2 ^ 62

/-- **Each order that the coordinator plans has its numbers in range.** If the names of its parts differ, the order is formed, names the
sets that the profile asks for, and fits the parts that it carries. -/
def PlansFit : Prop := ∀ (p : Profile) (B : Books) busy attempts salts o B', p.Valid → B.Sound p →
  B.order p busy attempts salts = (.ok o, B') → B'.Sound p ∧ o.Sized p ∧ (B.Apart → B'.Apart ∧
    o.Formed ∧ Order.Sets p B.preparers o.online ∧ o.Fits p ((B'.carried o).map (·.2)))

end Refine.Yedoma
