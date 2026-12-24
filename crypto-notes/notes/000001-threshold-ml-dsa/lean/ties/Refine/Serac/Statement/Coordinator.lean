import Refine.Serac.Statement.Release
import Refine.Serac.Statement.Pool
import Refine.Serac.Statement.Seal
import Refine.NunatakCores.Statement.Coordinator
import Rust.Serac.Funs.Coordinator
/-! # The coordinator

Sections 4 to 7 and 10 of specs/serac.md, as an honest coordinator follows them. Where the text is silent the functions follow the code, as on the batch, items,
kit and turn that come next, the idle nonces and pools that are dropped, and the counts. A board holds what changes between calls. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes)
open Fips204 (ml65 real verifyMu centre norm)
open Refine.Mldsa (used centre1 assembleOn IsPublic)

/-- What the coordinator knows of a block or a nonce. A nonce of the first kind has its pool and the sums of its deposits. -/
structure Known where (id : Ident) (part : ℕ) (state : Stand) (pool : Option Bytes) (sums : Both)
/-- A pool with its sums, and its free kits with their numbers and sums. -/
structure Stock where (id : Bytes) (sums : Both) (free : List (ℕ × Both))
/-- An attempt in flight: the digest d, the last step that was asked for, the common part and the private sums of its reply, the pool of its
kit, and the sums of its kit and its nonce. -/
structure Live where
  of : Due
  view : Shown
  d : Bytes
  sent : ℕ
  common : Bytes
  sums : List Bytes
  pool : Bytes
  (kit nonce : Both)
structure Counts where (started tried stages kits nonces passed void : ℕ) (lost : ℕ × ℕ)
structure Board where
  turn : ℕ
  items : List Known
  pools : List Stock
  (spent dropped : List Ident)
  asked : ℕ × ℕ
  ready : List Due
  work : Option coordinator.Work
  /-- The digest of M', and μ. -/
  message : Option (Bytes × Bytes)
  (current ahead : Option Live)
  /-- The last message started the attempt ahead. -/
  due : Bool
  /-- The answers to the last message are still to come. -/
  waits : Bool
  closing : List Ident
  /-- The attempts that the last message closed and the kit that it named, until its answers have passed. -/
  told : List Ident
  lastKit : Option Ident
  counts : Counts
/-- What follows a round of signing. -/
inductive Next | send (messages : List Bytes) | signed (sig : Bytes) | empty (want : Want)

/-! ## Readings -/
def known (x : coordinator.Known) : Known := ⟨nameId x.«name», x.part.val, stand x.state, x.pool.map (bytes ·.val), both x.sums⟩
def stock (x : coordinator.Kits) : Stock := ⟨bytes x.«name».val, both x.sums, x.free.val.map fun y => (y.1.val, both y.2)⟩
def due (x : coordinator.Ready) : Due := ⟨(bytes x.batch.val, x.k.val), x.names.val.map nameId, nats x.difference.val⟩
def live (x : coordinator.Live) : Live := ⟨due x.of, shown x.view, bytes x.d.val, x.sent.val, bytes x.common.val, strings x.«private».val,
  bytes x.pool.val, both x.kit, both x.nonce⟩
def counts (x : coordinator.Counts) : Counts :=
  ⟨x.started.val, x.tried.val, x.stages.val, x.kits.val, x.nonces.val, x.passed.val, x.void.val, (x.lost.1.val, x.lost.2.val)⟩
def board (c : Coordinator) : Board where
  turn := c.turn.val
  items := c.items.val.map known
  pools := c.pools.val.map stock
  spent := c.spent.val.map nameId
  dropped := c.dropped.val.map nameId
  asked := (c.asked.1.val, c.asked.2.val)
  ready := c.ready.val.map due
  work := c.work
  message := c.message.map fun x => (bytes x.1.val, bytes x.2.val)
  current := c.current.map live
  ahead := c.ahead.map live
  due := c.ahead_due
  waits := c.waits
  closing := c.closing.val.map fun x => (bytes x.1.val, x.2.val)
  told := c.told.val.map fun x => (bytes x.1.val, x.2.val)
  lastKit := c.named.map nameId
  counts := counts c.counts
def turn : coordinator.Turn → Next
  | .Send m => .send (strings m.val)
  | .Signed s => .signed (bytes s.val)
  | .Empty w => .empty w
/-- No call changes the key, the terms, the signers or the choice to look ahead. -/
def Same (c c' : Coordinator) : Prop := c'.group = c.group ∧ c'.key = c.key ∧ c'.terms = c.terms ∧ c'.limits = c.limits ∧
  c'.signers = c.signers ∧ c'.look_ahead = c.look_ahead

/-! ## Sums of answers -/
section
variable (p : Profile) (S : ℕ) (answers : List Bytes)
/-- Where block number b begins in what signer j sends, and where its blocks of a stage end. -/
def offset (size : Part → ℕ) (b j : ℕ) : ℕ := ((((blocks p S).take b).filter (·.2.2.testBit j)).map size).sum
def stageEnd (j : ℕ) : ℕ := (opened (blocks p S) j * 23 + 7) / 8
/-- Each block of the reply is the sum over its openers. -/
def topReply : Bytes := (blocks p S).zipIdx.flatMap fun x =>
  (((listed S).zip answers).filter (x.1.2.2.testBit ·.1)).foldl
    (fun s a => xorBytes s ((a.2.drop (offset p S (topBytes p) x.2 a.1)).take (topBytes p x.1))) (.replicate (topBytes p x.1) 0)
def stageReply : Option Bytes :=
  (((listed S).zip answers).mapM fun a => (unpackQ (opened (blocks p S) a.1) (a.2.take (stageEnd p S a.1))).map (a.1, ·)).map fun all =>
    pack 23 ((blocks p S).zipIdx.flatMap fun x => (List.range x.1.2.1).map fun l =>
      ((all.filter (x.1.2.2.testBit ·.1)).map fun a => a.2[offset p S (·.2.1) x.2 a.1 + l]!).sum % q)
/-- D, and the two private sums of each signer. -/
def maskReply : Option Bytes := (((listed S).zip answers).mapM fun a => unpackP 1 ((a.2.drop (stageEnd p S a.1)).take 7)).map fun all =>
  pack 49 [(all.map (·[0]!)).sum % wideP]
def tagReplies : Option (List Bytes) := tagSums (((listed S).zip answers).map fun a => a.2.drop (stageEnd p S a.1 + 7)) 0
/-- The reply to the top or to a stage, from the answers without their seals, and whether the attempt passes the tests. -/
def Live.add (x : Live) : Except Abort (Live × Bool) := do
  let answers := unsealAll p S x.d x.sent answers
  let common ← if x.sent = 0 then pure (topReply p S answers) else orElse .Malformed do
    pure ((← stageReply p S answers) ++ (← if x.sent = stages p then maskReply p S answers else pure []))
  let sums ← if x.sent = stages p ∧ p.kind = .First then orElse .Malformed (tagReplies p S answers) else pure x.sums
  let (view, passes) ← take p x.view x.sent common
  pure ({ x with view, d := next x.d common, common, sums }, passes)
/-- Bytes that signer j sends in a step. In the first kind Open and Answer follow the stages. -/
def sends (step j : ℕ) : ℕ :=
  if p.kind = .Second ∨ step ≤ stages p then sentBytes p (blocks p S) step j else if step = stages p + 1 then 69 else answerBytes (T p)
end

/-! ## Signing -/
def none' : Both := ⟨[], []⟩
/-- Ten bytes for each of the first n names. -/
def nameBytes (n : ℕ) (names : List Ident) : Bytes := (names.take n).flatMap fun x => x.1.take 8 ++ le 2 x.2
/-- The last place of an item with this name, and the item. -/
def placeOf (items : List Known) (x : Ident) : Option ℕ := lastOf (·.id = x) items
def itemOf (items : List Known) (x : Ident) : Option Known := (placeOf items x).bind (items[·]?)
/-- The last pool with a free kit, among those with this name if there is one. -/
def stocked (pools : List Stock) (x : Option Bytes) : Option ℕ := lastOf (fun s => s.free ≠ [] ∧ ∀ g ∈ x, g = s.id) pools
def restate (items : List Known) (old new : Stand) : List Known := items.map fun h => if h.state = old then { h with state := new } else h

namespace Board
variable (c : Coordinator) (b : Board)
/-- Frees the items of an attempt, and notes that the signers must close it. -/
def close (x : Live) : Board := { b with items := restate b.items (.bound x.of.key) .free, closing := b.closing ++ [x.of.key] }
def closeIf (x : Option Live) : Board := x.elim b b.close
/-- Closes an attempt whose last message a signer may have missed or refused. Its names that no item bears are listed toward all holders. -/
def cut (x : Live) : Board := { b with dropped := b.dropped ++ x.of.names.filter fun y => placeOf b.items y = none }.close x
/-- After a message that a signer may have missed or refused, its kit is listed toward all holders, and the attempts that it closed are closed again. -/
def retell : Board := { b with dropped := b.dropped ++ b.lastKit.toList, closing := b.closing ++ b.told, told := [], lastKit := none }
def cutIf (x : Option Live) : Board := x.elim b b.cut
def closeFlights : Board := { ({ b.retell with current := none, ahead := none }.cutIf b.current).closeIf b.ahead with waits := false }
/-- Starts the next attempt on the message (h, μ), if one is ready. -/
def start (M : Bytes × Bytes) (m : List Bytes) : Option Live × Board × List Bytes := match b.ready.getLast? with
  | none => (none, b, m)
  | some a => (some ⟨a, opening c.group.profile c.signers.val a.difference M.2, first a.key.1 a.key.2 M.1, 0, [], [], .replicate 64 0, none', none'⟩,
      { b with ready := b.ready.dropLast, counts := { b.counts with started := b.counts.started + 1 } }, m.map (· ++ head 0 a.key))
/-- Each message begins with Close for up to 252 attempts, the last one first. -/
def closed : List Bytes × Board := (List.replicate (T c.group.profile) ((b.closing.reverse.take 252).flatMap (head 3)),
  { b with closing := b.closing.take (b.closing.length - 252), due := false, waits := true, told := b.closing.reverse.take 252 })
def tried : Board := { b with counts := { b.counts with tried := b.counts.tried + 1 } }
/-- With no attempt in flight. If none is ready, eight or more closes go out alone. -/
def opens (M : Bytes × Bytes) : Next × Board :=
  if b.ready = [] then if b.closing.length < 8 then (.empty .Attempts, b) else (.send (b.closed c).1, (b.closed c).2)
  else let (m, b) := b.closed c; let (x, b, m) := b.start c M m; (.send m, { b.tried with current := x })
/-- The pool that gives the kit of an attempt: that of its nonce in the first kind, and any in the second. -/
def source (x : Live) : Option ℕ := (itemOf b.items x.of.names[0]!).bind fun h => stocked b.pools h.pool
/-- The last stage names the last free kit of this pool. -/
def nameKit (x : Live) (m : List Bytes) : Board × Live × List Bytes :=
  ((b.source x).bind fun i => b.pools[i]?.bind fun s => s.free.getLast?.map fun κ =>
    ({ b with pools := b.pools.set i { s with free := s.free.dropLast }, lastKit := some (s.id, κ.1), counts := { b.counts with kits := b.counts.kits + 1 } },
      { x with d := withKit x.d (s.id, κ.1), pool := s.id, kit := κ.2 }, m.map (· ++ nameBytes 1 [(s.id, κ.1)]))).getD (b, x, m)
/-- The item with this name is forgotten, and gives its sums. Helpers are told of a block. -/
def spend (y : Ident) (x : Live) : Board × Live := ((placeOf b.items y).bind fun i => b.items[i]?.map fun h =>
  ({ b with items := out b.items i, spent := b.spent ++ if 0 < h.part then [h.id] else [] }, { x with nonce := h.sums })).getD (b, x)
/-- Starts the attempt ahead, if there is none. -/
def look (M : Bytes × Bytes) (m : List Bytes) : Board × List Bytes :=
  if c.look_ahead ∧ b.ahead = none then let (x, b, m) := b.start c M m; ({ b with ahead := x, due := x.isSome }, m) else (b, m)
/-- Reply and Next for an attempt in flight. A stage spends its block and starts the next attempt, and the step after them spends the nonce. -/
def advance (M : Bytes × Bytes) (x : Live) : Next × Board :=
  let n := stages c.group.profile
  let (m, b) := b.closed c
  let m := m.mapIdx fun i y => y ++ head 1 x.of.key ++ x.common ++ x.sums.getD i [] ++ head 2 x.of.key
  let x := { x with sums := [], sent := x.sent + 1 }
  let (b, x, m) := if x.sent = n then b.nameKit x m else (b, x, m)
  let (b, x) := if x.sent ≤ n + 1 then b.spend x.of.names[x.sent % (n + 1)]! x else (b, x)
  let (b, m) := if x.sent ≤ n then b.look c M m else (b, m)
  (.send m, { b with current := some x })
/-- Takes up the attempt ahead if none is in flight. -/
def promote : Board := if b.current = none ∧ b.ahead ≠ none then { b.tried with current := b.ahead, ahead := none } else b
/-- Whether the attempt in flight waits for a kit. In the first kind it is closed. -/
def settle : Bool × Board :=
  let b := b.promote
  match b.current.filter fun x => x.sent + 1 = stages c.group.profile ∧ b.source x = none with
  | none => (false, b)
  | some x => if c.group.profile.kind = .First then (false, { b with current := none }.close x) else (true, b)
/-- The next message when no answer is due. -/
def goOn : Except Abort Next × Board := match b.message with
  | none => (.error .Order, b)
  | some M =>
    let r := { b with told := [], lastKit := none }.settle c
    let r := if r.1 then r else r.2.settle c
    if r.1 then (.ok (.empty .Kits), r.2) else
      let s := r.2.current.elim (r.2.opens c M) ({ r.2 with current := none }.advance c M)
      (.ok s.1, s.2)
/-- resume first closes the attempts in flight if answers are still to come. -/
def resume : Except Abort Next × Board := (if b.waits then b.closeFlights else b).goOn c
/-- begin, on a context and a message. -/
def begin (ctx M : Bytes) : Except Abort Next × Board :=
  let M' := le 1 0 ++ le 1 ctx.length ++ ctx ++ M
  if 255 < ctx.length then (.error .Malformed, b)
  else { b.closeFlights with message := some (digest "serac/message" M', real.h (bytes c.group.tr.val ++ M') 64) }.goOn c
/-- The answers to the top of the attempt ahead. It is closed unless it passes. -/
def takeAhead (answers : List Bytes) : Board := match b.ahead.filter fun _ => b.due with
  | none => b
  | some x => match x.add c.group.profile c.signers.val answers with
    | .ok (x, true) => { b with ahead := some x }
    | _ => { b.tried with ahead := none }.close x
/-- After a refusal it closes both attempts in flight. -/
def refuse (x : Live) (e : Abort) : Except Abort Next × Board :=
  let b := b.retell.cut x
  (.error e, { b with ahead := none }.closeIf b.ahead)
/-- The signature from the sum z of the responses: the hints toward w₁, and the verdict of Verify. -/
def finish (x : Live) (z : List Fq) : Except Abort Next × Board :=
  let g := c.group
  let z := byPlace 5 (z[·]!)
  let b := { b with counts := { b.counts with passed := b.counts.passed + if norm (centre z) < 2 ^ 21 then 1 else 0 } }
  match b.message.bind fun M => (assembleOn ml65 (matrix g) (centre1 x.view.c) (bytes g.pk.val) (x.view.ct.take 48) z x.view.w1).filter
    fun sig => verifyMu ml65 real used (bytes g.pk.val) M.2 sig = some true with
  | some sig => (.ok (.signed sig), { b.close x with message := none, told := [], lastKit := none })
  | none => (b.close x).goOn c
/-- The steps after the stages: the release, or Open and Answer. -/
def release (x : Live) (own : List Bytes) : Option (Except Abort Next × Board) :=
  let p := c.group.profile
  let S := c.signers.val
  if p.kind = .Second ∨ stages p + 1 < x.sent then
    (if p.kind = .Second then released (f p + 1) x.d S own else answered x.d x.common S x.kit own).map fun
      | .ok z => b.finish c x z
      | .error e => b.refuse x e
  else some <| match (lastOf (·.id = x.pool) b.pools).bind (b.pools[·]?) with
    | none => b.refuse x .Used
    | some s => (openReply p.scale.val (chal x.view.c) x.view.d s.sums x.kit x.nonce own).elim (b.refuse x .Malformed) fun common =>
        { b with current := some { x with common } }.goOn c
/-- The answers to closes alone are empty. -/
def heard (answers : List Bytes) : Except Abort Next × Board :=
  if ¬ b.waits then (.error .Order, b) else if Sizes answers (T c.group.profile) 0 then { b with waits := false }.goOn c else (.error .Malformed, b.closeFlights)
/-- round, on the answers of the signers. It gives none if the stream of a lock holds too few strings under q. -/
def round (answers : List Bytes) : Option (Except Abort Next × Board) := match b.current with
  | none => some (b.heard c answers)
  | some x =>
    let p := c.group.profile
    let S := c.signers.val
    let b := { b with current := none, waits := false }
    let own := List.zipWith (fun j a => a.take (sends p S x.sent j)) (listed S) answers
    let more := List.zipWith (fun j a => a.drop (sends p S x.sent j)) (listed S) answers
    if answers.map List.length ≠ (listed S).map fun j => sends p S x.sent j + if b.due then sends p S 0 j else 0 then
      some (b.refuse x .Malformed)
    else if stages p < x.sent then
      { b with counts := { b.counts with nonces := b.counts.nonces + if x.sent = stages p + 1 then 1 else 0 } }.release c x own
    else
      let b := { b with counts := { b.counts with stages := b.counts.stages + if 0 < x.sent then 1 else 0 } }
      some <| match x.add p S own with
      | .ok (x, passes) => let b := b.takeAhead c more
        (if passes then { b with current := some x } else b.close x).goOn c
      | .error e => b.refuse x e
end Board

/-! ## Batches -/
/-- Takes out the items that meet a test, and lists their names. -/
def pull (hit : Known → Prop) (items : List Known) (list : List Ident) : List Known × List Ident :=
  sweep (fun m i => ∃ h ∈ m.1[i]?, hit h) (fun m i => (out m.1 i, m.2 ++ (m.1[i]?.map (·.id)).toList)) items.length 0 (items, list)
/-- The nonces that name a pool. -/
def naming (items : List Known) (g : Bytes) : ℕ := items.countP (·.pool = some g)
/-- A part takes the first n free items, as long as one byte counts the listed batches. The state holds the items that were read, the listed
batches and the names. -/
def carryOne (n part : ℕ) (s : List Known × List Bytes × List Ident) (h : Known) : List Known × List Bytes × List Ident :=
  if s.2.2.length < n ∧ h.part = part ∧ h.state = .free ∧ (h.id.1 ∈ s.2.1 ∨ s.2.1.length < 255) then
    (s.1 ++ [{ h with state := .locked }], if h.id.1 ∈ s.2.1 then s.2.1 else s.2.1 ++ [h.id.1], s.2.2 ++ [h.id])
  else (s.1 ++ [h], s.2)
/-- The items, the listed batches and the names of each part, for n attempts. -/
def carry (n : ℕ) (items : List Known) : ℕ → List Known × List Bytes × List (List Ident)
  | 0 => (items, [], [])
  | part + 1 => let s := carry n items part
    let r := s.1.foldl (carryOne n part) ([], s.2.1, [])
    (r.1, r.2.1, s.2.2 ++ [r.2.2])

namespace Board
variable (c : Coordinator) (b : Board)
/-- Drops the free nonces whose pool has no kit left, and each pool but the last that has no further use. -/
def tidy : Board :=
  let r := pull (fun h => h.state = .free ∧ h.pool ≠ none ∧ stocked b.pools h.pool = none) b.items b.dropped
  let idle (s : Stock) : Bool := decide (b.current.map (·.pool) ≠ some s.id ∧
    if c.group.profile.kind = .First then naming r.1 s.id = 0 else s.free = [])
  let gone := b.pools.dropLast.filter idle
  { b with
    items := r.1, pools := b.pools.dropLast.filter (!idle ·) ++ b.pools.getLast?.toList, dropped := r.2 ++ gone.map (·.id, 65535),
    counts := { b.counts with lost := (b.counts.lost.1 + (b.items.length - r.1.length), b.counts.lost.2 + (gone.map (·.free.length)).sum) } }
/-- The batch that must come first. In the first kind a pool keeps two kits for each nonce that names it. -/
def lacks (attempts nonces : ℕ) : Want × Board :=
  let b := (if b.message = none then b.closeFlights else b).tidy c
  (if attempts ≤ b.items.countP fun h => h.part = 0 ∧ h.state = .free then .Attempts
    else if c.group.profile.kind = .First ∧ ¬ ∃ s ∈ b.pools.getLast?, 2 * (naming b.items s.id + nonces) ≤ s.free.length then .Kits
    else .Nonces, b)
/-- The call for salts. Helpers get the spent blocks, and all holders the dropped items. -/
def ask : List Bytes × Board :=
  ((List.range (N c.group.profile)).map fun j => (if c.signers.val.testBit j then [] else nameBytes 1024 b.spent) ++ nameBytes 1024 b.dropped,
  { b with asked := (min b.spent.length 1024, min b.dropped.length 1024) })
/-- A request forgets the lists of the last call for salts. -/
def cleared : Board := { b with spent := b.spent.drop b.asked.1, dropped := b.dropped.drop b.asked.2, asked := (0, 0) }
/-- The coordinator's count of what a holder may hold passes 8,192 with a batch of this size. It sees no item of another set of signers, and no claim
compares it with a holder's count. It adds items, pools, kits, attempts (two of them in flight), what is
still to be listed or closed (a pool with 1,024 kits), and the item and kit of a message whose answers are due. -/
def Full (want : Want) (n : ℕ) : Prop :=
  8192 < b.items.length + b.spent.length + b.dropped.length + b.pools.length + (b.pools.map (·.free.length)).sum + b.ready.length + b.closing.length + 2 +
    1024 * b.dropped.countP (·.2 = 65535) + b.told.length + (if b.waits then 2 else 0) +
    match want with | .Attempts => (1 + stages c.group.profile) * n | .Nonces => n | .Kits => n + 1
def columns (n : ℕ) := carry n b.items (1 + stages c.group.profile)
/-- Attempts lock the items that they take. -/
def locked (want : Want) (n : ℕ) : Board := if want = .Attempts then { b with items := (b.columns c n).1 } else b
/-- Nonces are missing for attempts, or a pool for nonces of the first kind. -/
def Short (want : Want) (n : ℕ) : Prop :=
  want = .Attempts ∧ ((b.columns c n).2.2[0]!).length < n ∨ want = .Nonces ∧ c.group.profile.kind = .First ∧ b.pools = []
/-- The task of a request. -/
def Sets (n : ℕ) : Want → order.Task → Prop
  | .Attempts, .Attempts τ all => τ.val = b.turn ∧ partsOf all.val = (List.range n).map fun k => (b.columns c n).2.2.map (·[k]?)
  | .Nonces, .Nonces m pool => m.val = n ∧
      pool.map (bytes ·.val) = if c.group.profile.kind = .First then b.pools.getLast?.map (·.id) else none
  | .Kits, .Kits m => m.val = n
  | _, _ => False
/-- An item, a pool or an attempt bears the name of this batch. -/
def Knows (g : Bytes) : Prop :=
  g ∈ b.items.map (·.id.1) ++ b.pools.map (·.id) ++ (b.ready ++ (b.current.toList ++ b.ahead.toList).map (·.of)).map (·.key.1)
/-- Fail drops the locked items. After Verdict it also drops what the batch makes. -/
def fail (ended : Bool) : Board :=
  let made := (b.work.filter fun _ => ended).elim [] fun w =>
    (List.range ([stages c.group.profile, 1, 0][kindOf w.order.task]! * countOf w.order.task) ++ [65535]).map (bytes w.relay.g.val, ·)
  let r := pull (·.state = .locked) b.items (b.dropped ++ made)
  { b with items := r.1, dropped := r.2, work := none }
def discard : Board := { b with
  items := [], pools := [], spent := [], dropped := [], asked := (0, 0), ready := [], work := none, message := none, current := none,
  ahead := none, closing := [], told := [], lastKit := none, waits := false }
/-- The sums of the helpers' deposits, once the batch has ended. -/
def deposits (ended : Bool) (answers : List Bytes) : Except Abort (List Both) :=
  let p := c.group.profile
  let sent := (helpers p c.signers.val).map (answers[·]!)
  match (b.work.filter fun _ => ended ∧ answers.length = N p).map fun w : coordinator.Work => w.order.task with
  | none => .error .Order
  | some (.Nonces n (some _)) => orElse .Malformed (summed (.replicate n.val (256, 0)) sent)
  | some (.Kits n) =>
    if p.kind = .First then orElse .Malformed (summed ((129, 1) :: .replicate n.val (1 + T p, 63 + T p)) sent) else .ok []
  | _ => .ok []
/-- Part x.2 of the attempt with this key. A new block is held, and the item is bound, unless the attempt is void: then its blocks are spent. -/
def hold (key : Ident) (void : Bool) (b : Board) (x : (Option Ident × Ident) × ℕ) : Board :=
  let b := if x.1.1 = none then { b with items := b.items ++ [⟨x.1.2, x.2, .free, none, none'⟩] } else b
  (placeOf b.items x.1.2).elim b fun i =>
    if void ∧ 0 < x.2 then { b with items := out b.items i, spent := b.spent ++ [x.1.2] }
    else { b with items := b.items.modify i fun h => { h with state := if void then .free else .bound key } }
/-- The pass of the batch in work, from the sums of deposits and what attempts have shown. New attempts start after the older ones. -/
def pass (w : coordinator.Work) (sums : List Both) (seen : List (Bool × List ℕ)) : Board :=
  let g := bytes w.relay.g.val
  let b := { b with work := none }
  match w.order.task with
  | .Attempts .. =>
    let names := named w.order
    let b' := seen.zipIdx.foldl (fun b a => ((names[a.2]!.zip (namesOf names g a.2)).zipIdx).foldl (hold (g, a.2) a.1.1) b) b
    { b' with
      ready := ((seen.zipIdx.filter (!·.1.1)).map fun a => ⟨(g, a.2), namesOf names g a.2, a.1.2⟩).reverse ++ b.ready,
      counts := { b.counts with void := b.counts.void + seen.countP (·.1) } }
  | .Nonces n pool => { b with
      items := b.items ++ (List.range n.val).reverse.map fun i => ⟨(g, i), 0, .free, pool.map (bytes ·.val), sums.getD i none'⟩ }
  | .Kits n => { b with pools := b.pools ++ [⟨g, sums.getD 0 none', (List.range n.val).reverse.map fun i => (i, sums.getD (i + 1) none')⟩] }
end Board

/-! ## Claims -/
def FitDue (p : Profile) (a : Due) : Prop := a.names.length = 1 + stages p ∧ a.difference.length = 1536
structure FitLive (p : Profile) (S : ℕ) (x : coordinator.Live) : Prop where
  of : FitDue p (due x.of)
  view : FitView p S x.view
  common : x.common.val.length ≤ 2 ^ 13
  sums : x.«private».val = [] ∨ Sizes (strings x.«private».val) (T p) 64
  red : RedSix x.kit.p.val ∧ RedSix x.nonce.p.val
structure FitWork (p : Profile) (w : coordinator.Work) : Prop where
  count : countOf w.order.task ≤ 1024
  parts : (named w.order).length ≤ 128 ∧ ∀ a ∈ named w.order, a.length = 1 + stages p
  layout : kindOf w.order.task = 0 → w.layout.isSome
/-- The lengths and ranges that all calls keep. -/
structure FitCoordinator (c : Coordinator) : Prop where
  group : FitGroup c.group
  key : c.key.set = .MlDsa65 ∧ c.key.a = c.group.a ∧ IsPublic c.key (bytes c.group.pk.val)
  terms : Serves c.terms c.group.profile.cores
  limits : IsLimits c.limits c.group.profile
  signers : Chosen c.group.profile c.signers.val
  turn : c.turn.val < T c.group.profile
  items : ∀ h ∈ c.items.val, RedSix h.sums.p.val
  pools : ∀ s ∈ c.pools.val, RedSix s.sums.p.val ∧ s.free.val.length ≤ 1024 ∧ ∀ κ ∈ s.free.val, RedSix κ.2.p.val
  asked : c.asked.1.val ≤ c.spent.val.length ∧ c.asked.2.val ≤ c.dropped.val.length
  ready : ∀ a ∈ (board c).ready, FitDue c.group.profile a
  current : ∀ x ∈ c.current, FitLive c.group.profile c.signers.val x
  ahead : ∀ x ∈ c.ahead, FitLive c.group.profile c.signers.val x ∧ x.sent.val = 0
  work : ∀ w ∈ c.work, FitWork c.group.profile w
/-- The lists have under 2^30 entries in all, the step of the current attempt lies under 2^30, and the counts add up to under 2^62. -/
def Room (b : Board) : Prop :=
  b.items.length + b.pools.length + b.spent.length + b.dropped.length + b.ready.length + b.closing.length + b.told.length < 2 ^ 30 ∧
  (∀ x ∈ b.current, x.sent < 2 ^ 30) ∧ b.counts.started + b.counts.tried + b.counts.stages + b.counts.kits + b.counts.nonces +
    b.counts.passed + b.counts.void + b.counts.lost.1 + b.counts.lost.2 < 2 ^ 62
def Both.Holds (x : Both) (n : ℕ × ℕ) : Prop := x.p.length = n.1 ∧ x.k.length = n.2
/-- In the first kind, an attempt after its stages has the sums of its kit, and at Open those of its nonce and of each pool. -/
def Armed (c : Coordinator) (b : Board) : Prop := let p := c.group.profile
  p.kind = .First → ∀ x ∈ b.current, stages p < x.sent → x.kit.Holds (1 + T p, 63 + T p) ∧
    (x.sent = stages p + 1 → x.nonce.Holds (256, 0) ∧ ∀ s ∈ b.pools, s.sums.Holds (129, 1))
/-- c' is c with the board b. -/
def Becomes (c c' : Coordinator) (b : Board) : Prop := Same c c' ∧ FitCoordinator c' ∧ board c' = b
/-- The result of a call in signing. -/
def Turns (c : Coordinator) (s : Except Abort Next × Board) (r : core.result.Result coordinator.Turn Abort) (c' : Coordinator) : Prop :=
  Matches (fun t n => turn t = n) r s.1 ∧ Becomes c c' s.2
def empty : Board := ⟨0, [], [], [], [], (0, 0), [], none, none, none, none, false, false, [], [], none, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

variable [X : serac.Ext]

/-- **A new coordinator** knows no item. It refuses (Order) terms and signers that do not fit the key. -/
def Founds : Prop := Words64 → ∀ g terms (S : U32), FitGroup g → Coordinator.new g terms S ⦃ r =>
  if Chosen g.profile S.val ∧ Serves terms g.profile.cores ∧ terms.holders = g.holders then
    ∃ c, r = .Ok c ∧ FitCoordinator c ∧ c.group = g ∧ c.terms = terms ∧ c.signers = S ∧ c.look_ahead = true ∧ board c = empty ∧
      c.limits.kid = none
  else r = .Err .Order ⦄

/-- **Signing.** begin, resume and round return on all bytes, with the messages, the refusal and the board of the specification. -/
def Coordinates : Prop := Words64 → ∀ c, FitCoordinator c → Room (board c) →
  (∀ ctx M : Slice U8, Coordinator.begin c ctx M ⦃ r c' => Turns c ((board c).begin c (bytes ctx.val) (bytes M.val)) r c' ⦄) ∧
  Coordinator.resume c ⦃ r c' => Turns c ((board c).resume c) r c' ⦄ ∧
  ∀ (answers : Slice (alloc.vec.Vec U8)) s, Armed c (board c) → (board c).round c (strings answers.val) = some s →
    Coordinator.round c answers ⦃ r c' => Turns c s r c' ⦄

/-- **A signature that round gives passes the stock verifier**, on the μ that the board holds. -/
def Verified : Prop := ∀ c (b b' : Board) answers sig, b.round c answers = some (.ok (.signed sig), b') →
  ∃ M ∈ b.message, verifyMu ml65 real used (bytes c.group.pk.val) M.2 sig = some true

/-- The batch in work, if there is one, says whether it has ended. -/
def Ended (b : Board) (ended : Bool) : Prop := ∀ w ∈ b.work, Relay.ended w.relay = .ok ended
/-- The call that builds the program of a task returns x. -/
def Plans (c : Coordinator) (all : U32) (x : Except Abort (Option attempts.Layout × seed_engine.program.Plan)) : order.Task → Prop
  | .Attempts τ names => ∃ y, attempts.Layout.impl.new c.group.profile c.terms (c.signers, all, τ) names.deref = .ok y ∧
      Matches (fun a b => (some a.1, a.2) = b) y x
  | .Nonces n _ => ∃ y, nonces.Layout.new c.limits c.terms c.signers all n = .ok y ∧ Matches (fun a b => (none, a.2) = b) y x
  | .Kits n => ∃ y, kits.plan c.group.profile c.terms c.signers all n = .ok y ∧ Matches (fun a b => (none, a) = b) y x
/-- The request names the key, the set-up and all holders, and holds the order and the salts. -/
def Asks (c : Coordinator) (o : order.Order) (salts : List Bytes) (r : seed_engine.name.Request) : Prop :=
  r.kid = c.group.kid ∧ r.setup = c.group.setup ∧ r.preparers.val = everyone c.group.profile ∧ r.outsiders.val = 0 ∧
  bytes r.body.val = body o ∧ r.salts.val.map (bytes ·.val) = salts

/-- **Requests.** lacks (on a number of nonces under 2^30) and ask return. request refuses while a batch is in work or on a count out of range (Order), on salts of another form
(Malformed), if its own count passes 8,192 (Full: Order, after it has forgotten the lists of the last call for salts) and if items are missing (Used). Else it goes on as the layout and the relay answer. The layouts refuse counts above 128 nonces
and 1,024 kits, so the last part leaves out no count that they take. -/
def Asking : Prop := Words64 → ∀ c, FitCoordinator c → Room (board c) →
  let p := c.group.profile
  (∀ attempts nonces : Usize, nonces.val < 2 ^ 30 → Coordinator.lacks c attempts nonces ⦃ r c' =>
    r = ((board c).lacks c attempts.val nonces.val).1 ∧ Becomes c c' ((board c).lacks c attempts.val nonces.val).2 ⦄) ∧
  Coordinator.ask c ⦃ r c' => strings r.val = ((board c).ask c).1 ∧ Becomes c c' ((board c).ask c).2 ⦄ ∧
  ∀ want (n : Usize) (salts : Slice (alloc.vec.Vec U8)),
    let b := (board c).cleared
    let b' := b.locked c want n.val
    if c.work.isSome ∨ n.val = 0 ∨ want = .Attempts ∧ 128 < n.val then Coordinator.request c want n salts ⦃ r c' => r = .Err .Order ∧ c' = c ⦄
    else if ¬ Sizes (strings salts.val) (N p) 64 then Coordinator.request c want n salts ⦃ r c' => r = .Err .Malformed ∧ c' = c ⦄
    else if b.Full c want n.val then Coordinator.request c want n salts ⦃ r c' => r = .Err .Order ∧ Becomes c c' b ⦄
    else if b.Short c want n.val then Coordinator.request c want n salts ⦃ r c' => r = .Err .Used ∧
      Becomes c c' (if want = .Attempts then { b' with items := restate b'.items .locked .free } else b) ⦄
    else ∃ task, ∃ all : U32, b.Sets c n.val want task ∧ all.val = everyone p ∧
      (∀ e, Plans c all (.error e) task → Coordinator.request c want n salts ⦃ r c' => r = .Err e ∧ Becomes c c' b' ⦄) ∧
      ∃ request id, Asks c ⟨c.signers, task⟩ (strings salts.val) request ∧ bytes id.val = rid request [] ∧
        ∀ layout plan relay, n.val ≤ 1024 → Plans c all (.ok (layout, plan)) task → Relay.new plan id = .ok relay →
          Coordinator.request c want n salts ⦃ r c' => (∃ m, r = .Ok m ∧ bytes m.val = requestBytes request) ∧ Becomes c c' { b' with
            turn := if want = .Attempts then (b.turn + dealing p) % T p else b.turn, work := some ⟨relay, layout, ⟨c.signers, task⟩⟩ } ⦄

/-- What attempts have shown: for each one whether it is void, and J'. Other batches show nothing. -/
def Sees (c : Coordinator) (w : coordinator.Work) (seen : List (Bool × List ℕ)) : Prop :=
  seen.length = (named w.order).length ∧ (∀ a ∈ seen, a.2.length = 1536) ∧ (kindOf w.order.task = 0 →
    ∀ l ∈ w.layout, ∃ v, attempts.seen c.group.profile l w.relay = .ok v ∧ v.val.map (fun a => (a.1, nats a.2.val)) = seen)

/-- **Batches.** fail and discard return. batch goes on as the relay answers, and refuses (Used) a last digest that the board knows. passed
returns on all answers. A refusal fails the batch. -/
def Hosts : Prop := Words64 → ∀ c, FitCoordinator c → Room (board c) →
  Coordinator.discard c ⦃ c' => Becomes c c' (board c).discard ⦄ ∧
  (∀ ended, Ended (board c) ended → Coordinator.fail c ⦃ c' => Becomes c c' ((board c).fail c ended) ⦄ ∧
    ∀ answers : Slice (alloc.vec.Vec U8), match (board c).deposits c ended (strings answers.val) with
      | .error e => Coordinator.passed c answers ⦃ r c' => r = .Err e ∧ Becomes c c' ((board c).fail c ended) ⦄
      | .ok sums => ∀ w ∈ c.work, ∀ seen, Sees c w seen →
          Coordinator.passed c answers ⦃ r c' => r = .Ok () ∧ Becomes c c' ((board c).pass w sums seen) ⦄) ∧
  ∀ messages, match c.work with
    | none => Coordinator.batch c messages ⦃ r c' => r = .Err .Order ∧ c' = c ⦄
    | some w => ∀ answer relay ended, Relay.round w.relay messages = .ok (answer, relay) → Relay.ended relay = .ok ended →
      let b := { board c with work := some { w with relay } }
      Coordinator.batch c messages ⦃ r c' => match answer with
        | .Ok replies => if ended ∧ b.Knows (bytes relay.g.val) then r = .Err .Used ∧ Becomes c c' (b.fail c false)
          else r = .Ok (replies, ended) ∧ Becomes c c' b
        | .Err e => r = .Err e ∧ Becomes c c' (b.fail c ended) ⦄

end Refine.Serac
