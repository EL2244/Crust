import Refine.NunatakCores.Statement.View
import Refine.NunatakCores.Statement.Keys
import Refine.NunatakCores.Statement.Pool
import Rust.NunatakCores.Funs.Coordinator
/-! # The coordinator

Sections 4, 5 and 8 of specs/nunatak-cores.md, as an honest coordinator follows them. A board holds what changes between calls. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (ml65 real verifyMu integerToBytes)
open Refine.Mldsa (used centre1 assembleOn IsPublic IsPublicOn)

/-- What the coordinator knows of an item. -/
structure Known where (id : Ident) (rid : Bytes) (part : ℕ) (g : Bytes) (state : Stand)
/-- An attempt that may start, with the names of its items and D or J. -/
structure Due where (key : Ident) (names : List Ident) (difference : List ℕ)
/-- An attempt in flight: the last step that was asked for, the common part and the private sums of its reply, and g. -/
structure Live where (of : Due) (view : Shown) (sent : ℕ) (common : Bytes) (sums : List Bytes) (g : Bytes)
structure Tally where (started tried blocks nonces released void : ℕ)
structure Board where
  items : List Known
  (spent dropped : List Ident)
  asked : ℕ × ℕ
  ended : Option (Bytes × List Ident)
  ready : List Due
  work : Option coordinator.Work
  mu : Option Bytes
  (current ahead : Option Live)
  /-- The last message started the attempt ahead. -/
  due : Bool
  closing : List Ident
  approved : Option Bytes
  macs : List Bytes
  counts : Tally
/-- What follows a round of signing. -/
inductive Next | send (messages : List Bytes) | ask (message : Bytes) | signed (sig : Bytes) | empty

/-! ## Readings -/
def strings (l : List (alloc.vec.Vec U8)) : List Bytes := l.map (bytes ·.val)
def known (x : coordinator.Known) : Known := ⟨nameId x.«name», bytes x.rid.val, x.part.val, bytes x.g.val, stand x.state⟩
def due (x : coordinator.Ready) : Due := ⟨(bytes x.batch.val, x.k.val), x.names.val.map nameId, nats x.difference.val⟩
def live (x : coordinator.Live) : Live := ⟨due x.of, shown x.view, x.sent.val, bytes x.common.val, strings x.«private».val, bytes x.g.val⟩
def board (c : Coordinator) : Board where
  items := c.items.val.map known
  spent := c.spent.val.map nameId
  dropped := c.dropped.val.map nameId
  asked := (c.asked.1.val, c.asked.2.val)
  ended := c.ended.map fun x => (bytes x.1.val, x.2.val.map nameId)
  ready := c.ready.val.map due
  work := c.work
  mu := c.mu.map (bytes ·.val)
  current := c.current.map live
  ahead := c.ahead.map live
  due := c.ahead_due
  closing := c.closing.val.map fun x => (bytes x.1.val, x.2.val)
  approved := c.approved.map (bytes ·.val)
  macs := strings c.macs.val
  counts := ⟨c.counts.started.val, c.counts.tried.val, c.counts.blocks.val, c.counts.nonces.val, c.counts.released.val, c.counts.void.val⟩
def turn : coordinator.Turn → Next
  | .Send m => .send (strings m.val)
  | .Ask m => .ask (bytes m.val)
  | .Signed s => .signed (bytes s.val)
  | .Empty => .empty
/-- No call changes the key, the set-up, the parties or the choice to look ahead. -/
def Same (c c' : Coordinator) : Prop := c'.group = c.group ∧ c'.key = c.key ∧ c'.terms = c.terms ∧ c'.setup = c.setup ∧
  c'.limits = c.limits ∧ c'.roles = c.roles ∧ c'.approvers = c.approvers ∧ c'.look_ahead = c.look_ahead

/-! ## Sums of answers -/
/-- The len bytes of each answer from place i on. -/
def cut (answers : List Bytes) (i len : ℕ) : List Bytes := answers.map fun a => (a.drop i).take len
/-- The sum of vectors of n values modulo m. -/
def added (m n : ℕ) (parts : List (List ℕ)) : List ℕ := (List.range n).map fun l => (parts.map (·[l]!)).sum % m
def sumQ (n : ℕ) (parts : List Bytes) : Option (List ℕ) := (parts.mapM (unpackQ n)).map (added q n)
/-- The 64 bytes that signer j sends toward the tags of signer v. -/
def toward (answers : List Bytes) (i j v : ℕ) : Bytes := (answers[j]!.drop (i + 64 * if v < j then v else v - 1)).take 64
/-- The two private sums of each signer, unless a term over F is out of range. -/
def tagSums (answers : List Bytes) (i : ℕ) : Option (List Bytes) :=
  let t := answers.length
  if ∀ j < t, ∀ v < t, v ≠ j → (unpackQ 11 ((toward answers i j v).take 32)).isSome then
    some ((List.range t).map fun v =>
      fBytes (∑ j ∈ (Finset.range t).erase v, fOf ((unpackQ 11 ((toward answers i j v).take 32)).getD [])) ++
      kBytes (∑ j ∈ (Finset.range t).erase v, kOf ((toward answers i j v).drop 32)))
  else none
/-- The sum of the releases. -/
def releases (p : profile.Profile) (answers : List Bytes) : Option (List ℕ) := match releaseBits p with
  | none => sumQ 1280 (cut answers 0 3680)
  | some w => (answers.mapM (unpack w 1280)).map (added (2 ^ w) 1280)
/-- The reply to a step before the release, from the answers at place i on, and whether the attempt passes the tests. -/
def Live.add (g : key.Group) (f : Live) (answers : List Bytes) (i : ℕ) : Except Abort (Live × Bool) := do
  let len := replyBytes g.profile f.sent
  let common ← if f.sent = 0 then pure ((cut answers i len).foldl xorBytes (List.replicate len 0))
    else orElse .Malformed ((sumQ (len * 8 / 23) (cut answers i len)).map (pack 23))
  let sums ← if g.profile.stages.val < f.sent then orElse .Malformed (tagSums answers (i + len)) else pure f.sums
  let (view, passes) ← take g.profile (tOf g) f.view f.sent common
  pure ({ f with common, sums, view }, passes)
/-- The signature from the releases: z, the hints toward w₁, and the verdict of Verify. -/
def Live.finish (g : key.Group) (f : Live) (mu : Bytes) (answers : List Bytes) : Except Abort (Option Bytes) := do
  let sum ← orElse .Malformed (releases g.profile answers)
  let z ← orElse .Test (response g.profile f.view (f.g.map (·.val)) sum)
  pure ((assembleOn ml65 (matrix g) (centre1 f.view.c) (bytes g.pk.val) (f.view.ct.take 48) z f.view.w1).filter fun sig =>
    verifyMu ml65 real used (bytes g.pk.val) mu sig = some true)

/-! ## Signing -/
/-- The head of an entry. -/
def head (kind : ℕ) (x : Ident) : Bytes := le 1 kind ++ x.1.take 8 ++ le 1 x.2
/-- The last place of an item with this name. -/
def placeOf (items : List Known) (x : Ident) : Option ℕ := ((List.range items.length).filter fun i => ∃ h ∈ items[i]?, h.id = x).getLast?
def Sizes (messages : List Bytes) (count len : ℕ) : Prop := messages.length = count ∧ ∀ m ∈ messages, m.length = len

namespace Board
variable (c : Coordinator) (b : Board)
/-- Frees the items of an attempt, and notes that the signers must close it. -/
def close (f : Live) : Board := { b with
  items := b.items.map fun h => if h.state = .bound f.of.key then { h with state := .free } else h, closing := b.closing ++ [f.of.key] }
def closeIf (f : Option Live) : Board := f.elim b b.close
/-- Each of these names under which no item is known is listed toward all. -/
def listUnknown (names : List Ident) : Board := { b with dropped := b.dropped ++ names.filter fun x => placeOf b.items x = none }
/-- An attempt is closed whose last message may not have reached all signers. Its names under which no item is known, as after a spend,
are listed toward all preparers. -/
def giveUp (f : Live) : Board := (b.listUnknown f.of.names).close f
def closeFlights : Board :=
  let b' : Board := { b with current := none, ahead := none }
  (b.current.elim b' b'.giveUp).closeIf b.ahead
def unapprove : Board := { b with approved := none, macs := [] }
/-- The batch of the next attempt, if its approvers are still to be asked. -/
def unapproved : Option Bytes := (b.ready.getLast?.map (·.key.1)).filter fun g => c.approvers.val ≠ 0 ∧ b.approved ≠ some g
/-- Starts the next attempt, if one is ready and approved. The MACs that are still to be sent go before Start. -/
def start (mu : Bytes) (m : List Bytes) : Option Live × Board × List Bytes :=
  match b.ready.getLast?.filter fun _ => b.unapproved c = none with
  | none => (none, b, m)
  | some a => (some ⟨a, opening c.group.profile a.difference mu, 0, [], [], []⟩,
      { b with ready := b.ready.dropLast, macs := [], counts := { b.counts with started := b.counts.started + 1 } },
      m.mapIdx fun i x => x ++ b.macs[i]?.elim [] (head 4 a.key ++ ·) ++ head 0 a.key)
/-- Each message begins with Close for up to 252 attempts, the last one first. They stay on the list, which round and discard shorten. -/
def closed : List Bytes × Board := (List.replicate (T c.group.profile) ((b.closing.reverse.take 252).flatMap (head 3)),
  { b with due := false })
/-- With no attempt in flight. -/
def opens (mu : Bytes) : Next × Board :=
  if b.ready = [] then (.empty, b) else match b.unapproved c with
    | some g => (.ask (g ++ le 4 c.roles.signers.val), b)
    | none => let (m, b) := b.closed c; let (f, b, m) := b.start c mu m; (.send m, { b with current := f })
/-- The item with this name counts as spent, and gives its g. -/
def spend (x : Ident) (g : Bytes) : Board × Bytes := ((placeOf b.items x).bind fun i => b.items[i]?.map fun h =>
  ({ b with items := out b.items i, spent := b.spent ++ [h.id] }, h.g)).getD (b, g)
/-- Starts the attempt ahead, if there is none. -/
def look (mu : Bytes) (m : List Bytes) : List Bytes × Board :=
  if c.look_ahead ∧ b.ahead = none then let (f, b, m) := b.start c mu m; (m, { b with ahead := f, due := f.isSome }) else (m, b)
/-- Reply and Next for an attempt in flight. With a block or the nonce the next attempt starts. -/
def advance (mu : Bytes) (f : Live) : Next × Board :=
  let n := c.group.profile.stages.val + 1
  let (m, b) := b.closed c
  let m := m.mapIdx fun i x => x ++ head 1 f.of.key ++ f.common ++ f.sums.getD i [] ++ head 2 f.of.key
  let b := { b with counts := { b.counts with tried := b.counts.tried + if f.sent = 0 then 1 else 0 } }
  if f.sent < n then
    let (b, g) := b.spend f.of.names[(f.sent + 1) % n]! f.g
    let (m, b) := b.look c mu m
    (.send m, { b with current := some { f with sent := f.sent + 1, common := [], g } })
  else (.send m, { b with current := some { f with sent := f.sent + 1, common := [] } })
/-- The next message when no answer is due. -/
def goOn : Except Abort Next × Board := match b.mu, b.current, b.ahead with
  | none, _, _ => (.error .Order, b)
  | some mu, some f, _ => let r := { b with current := none }.advance c mu f; (.ok r.1, r.2)
  | some mu, none, some f => let r := { b with ahead := none }.advance c mu f; (.ok r.1, r.2)
  | some mu, none, none => let r := b.opens c mu; (.ok r.1, r.2)
/-- An attempt that waits for answers keeps no reply. If the current one waits, both flights are closed first as in begin, also before the refusal with
no message, and the approvers are asked again. -/
def resume : Except Abort Next × Board :=
  (if ∃ f ∈ b.current, f.common = [] then b.closeFlights.unapprove else b).goOn c
/-- begin, on a context and a message. -/
def begin (ctx M : Bytes) : Except Abort Next × Board :=
  if 255 < ctx.length then (.error .Malformed, b)
  else { b.closeFlights with mu := some (real.h (bytes c.group.tr.val ++ (le 1 0 ++ le 1 ctx.length ++ ctx ++ M)) 64) }.unapprove.goOn c
/-- approved, on the answers of the approvers, which hold one MAC for each signer. If the current attempt waits, the MACs are dropped. -/
def approve (answers : List Bytes) : Except Abort Next × Board :=
  let t := T c.group.profile
  if Sizes answers (members c.approvers.val).card (32 * t) then
    { b with approved := b.unapproved c, macs := (List.range t).map fun i => (cut answers (32 * i) 32).flatten }.resume c
  else (.error .Malformed, b)
/-- The answers to the top of the attempt ahead. It is closed unless it passes. -/
def takeAhead (answers : List Bytes) (i : ℕ) : Board := match b.ahead.filter fun _ => b.due with
  | none => b
  | some f => match f.add c.group answers i with
    | .ok (f, true) => { b with ahead := some f }
    | _ => { b with ahead := none }.close f
/-- After answers that are refused it gives up the attempt, closes the one ahead if this waited too, and drops the approval. -/
def refuse (f : Live) (e : Abort) : Except Abort Next × Board :=
  let b := b.giveUp f
  (.error e, (if b.due then { b with ahead := none }.closeIf b.ahead else b).unapprove)
/-- The step on the answers of the signers. -/
def answered (answers : List Bytes) : Except Abort Next × Board := match b.mu, b.current with
  | some mu, some f =>
    let p := c.group.profile
    let b := { b with current := none }
    if ¬ Sizes answers (T p) (sentBytes p f.sent + if b.due then 768 else 0) then b.refuse f .Malformed
    else if p.stages.val + 1 < f.sent then
      let b := { b with counts := { b.counts with released := b.counts.released + 1 } }
      match f.finish c.group mu answers with
      | .ok (some sig) => (.ok (.signed sig), { b with mu := none })
      | .ok none => b.goOn c
      | .error e => b.refuse f e
    else
      let b := { b with counts := { b.counts with
        blocks := b.counts.blocks + if 0 < f.sent ∧ f.sent ≤ p.stages.val then 1 else 0,
        nonces := b.counts.nonces + if p.stages.val < f.sent then 1 else 0 } }
      match f.add c.group answers 0 with
      | .ok (f, passes) => let b := b.takeAhead c answers (sentBytes p f.sent)
        (if passes then { b with current := some f } else b.close f).goOn c
      | .error e => b.refuse f e
  | _, _ => (.error .Order, { b with current := none })
/-- round takes the last 252 attempts off the list of those to close, and puts them back under the new ones at a refusal. These are the ones that the
last message closed, unless fail has added one since. -/
def round (answers : List Bytes) : Except Abort Next × Board :=
  let k := b.closing.length - 252
  let r := answered c { b with closing := b.closing.take k } answers
  (r.1, if r.1.isOk then r.2 else { r.2 with closing := r.2.closing.take k ++ b.closing.drop k ++ r.2.closing.drop k })

/-! ## Batches -/
/-- Ten bytes for each of the first 2,048 names. -/
def listing (names : List Ident) : Bytes := (names.take 2048).flatMap fun x => x.1.take 8 ++ le 2 x.2
/-- The call for salts. Helpers get the spent items, and all preparers the dropped ones. -/
def ask : List Bytes × Board :=
  ((Batch.listed c.roles.preparers.val).map fun j =>
    (if c.roles.signers.val.testBit j then [] else listing b.spent) ++ listing b.dropped,
  { b with asked := (min b.spent.length 2048, min b.dropped.length 2048), ended := none })
/-- Takes the item with this name out, and lists it as dropped. -/
def drop (x : Ident) : Board := ((placeOf b.items x).bind fun i => b.items[i]?.map fun h =>
  { b with items := out b.items i, dropped := b.dropped ++ [h.id] }).getD b
/-- n steps from place i on, which drop the locked items. -/
def sweep : ℕ → ℕ → Board → Board
  | 0, _, b => b
  | n + 1, i, b => match b.items[i]?.filter (·.state = .locked) with
    | some h => sweep n i { b with items := out b.items i, dropped := b.dropped ++ [h.id] }
    | none => sweep n (i + 1) b
/-- Drops the attempts and items of a batch that had passed. Its names under which no item is known are listed too. -/
def takeBack (g : Bytes) (names : List Ident) : Board :=
  let mine (f : Option Live) := f.filter (·.of.key.1 = g)
  let other (f : Option Live) := f.filter (·.of.key.1 ≠ g)
  names.foldl drop ((({ b with ready := b.ready.filter (·.key.1 ≠ g), current := other b.current, ahead := other b.ahead }.closeIf
    (mine b.ahead)).closeIf (mine b.current)).listUnknown names)
def fail : Board :=
  let b' := { b.unapprove with work := none, ended := none }
  let b' := b.ended.elim b' fun x => b'.takeBack x.1 x.2
  sweep b'.items.length 0 b'
/-- The items are listed toward helpers alone and no attempt is left to close, since the callers of the signers discard too. -/
def discard : Board := { b.unapprove with
  items := [], spent := b.spent ++ b.items.reverse.map (·.id), ended := none, ready := [], work := none, mu := none, current := none, ahead := none,
  closing := [] }
end Board

/-- One attempt takes the first free item of each part, as long as one byte counts the listed batches. The state holds the items that
were read, the listed batches and the parts. -/
def carryOne (s : List Known × List Bytes × List (Option Ident)) (h : Known) : List Known × List Bytes × List (Option Ident) :=
  if h.state = .free ∧ s.2.2[h.part]! = none ∧ (h.id.1 ∈ s.2.1 ∨ s.2.1.length < 255) then
    (s.1 ++ [{ h with state := .locked }], if h.id.1 ∈ s.2.1 then s.2.1 else s.2.1 ++ [h.id.1], s.2.2.set h.part (some h.id))
  else (s.1 ++ [h], s.2)
/-- The items, the listed batches and the attempts after n attempts. -/
def carry (parts : ℕ) (items : List Known) : ℕ → List Known × List Bytes × List (List (Option Ident))
  | 0 => (items, [], [])
  | n + 1 => let s := carry parts items n
    let r := s.1.foldl carryOne ([], s.2.1, List.replicate parts none)
    (r.1, r.2.1, s.2.2 ++ [r.2.2])
/-- The board when a request is made: the lists of the last call for salts are forgotten, and flights close if no signing goes on. -/
def Board.cleared (b : Board) : Board :=
  let b' := { b with spent := b.spent.drop b.asked.1, dropped := b.dropped.drop b.asked.2, asked := (0, 0) }
  if b.mu = none then b'.closeFlights else b'
/-- Room for n attempts, beside items, ready attempts, spent and dropped names, attempts to close and flights. A dropped name and the current attempt count twice. -/
def Board.Roomy (b : Board) (c : Coordinator) (n : ℕ) : Prop :=
  HasRoom c.group.profile (b.items.length + b.ready.length + (b.spent.length + 2 * b.dropped.length + b.closing.length) +
    (2 * b.current.toList.length + b.ahead.toList.length)) n
/-- With no attempt ready or in flight and no dropped name, up to n(2 + stages) of the last items are dropped. -/
def Board.shed (b : Board) (c : Coordinator) (n : ℕ) : Board :=
  let k := b.items.length - n * (2 + c.group.profile.stages.val)
  if b.ready = [] ∧ b.current = none ∧ b.ahead = none ∧ b.dropped = [] then
    { b with items := b.items.take k, dropped := (b.items.drop k).map (·.id) } else b
/-- The known item with this name. -/
def itemOf (items : List Known) (x : Ident) : Option Known := (placeOf items x).bind (items[·]?)
/-- The name of each listed batch, from the last carried item that names it, and g of each carried nonce. -/
def rids (l : List Known) (o : items.Order) : List Bytes := (batchesOf o).map fun g =>
  ((((carried o).filter (·.1 = g)).filterMap (itemOf l)).getLast?.map (·.rid)).getD g
def roundings (l : List Known) (o : items.Order) : List Bytes :=
  (named o).filterMap fun a => (a.head?.join.bind (itemOf l)).map (·.g)
/-- The order and the request for n attempts on these salts, with what is read from memory. -/
structure Asks (c : Coordinator) (n : ℕ) (salts : List Bytes) (o : items.Order) (r : seed_engine.name.Request)
    (names : Slice (Array U8 64#usize)) (g : Slice (alloc.vec.Vec U8)) : Prop where
  order : o.signers = c.roles.signers ∧ o.approvers = c.approvers ∧
    named o = (carry (1 + c.group.profile.stages.val) (board c).cleared.items n).2.2
  request : r.kid = c.group.kid ∧ r.setup = c.setup ∧ r.preparers = c.roles.preparers ∧ r.outsiders.val = 0 ∧
    bytes r.body.val = body o ∧ r.salts.val.map (bytes ·.val) = salts
  held : let items := (carry (1 + c.group.profile.stages.val) (board c).cleared.items n).1
    names.val.map (bytes ·.val) = rids items o ∧ strings g.val = roundings items o

/-- What a batch has shown: its last digest, g of each new nonce by index, and for each attempt whether it is void and D or J. -/
structure FitSeen (o : items.Order) (s : items.Seen) : Prop where
  count : s.attempts.val.length = (named o).length
  differences : ∀ a ∈ s.attempts.val, a.2.val.length = 1536
  once : (s.g.val.map (·.1)).Nodup
/-- Part x.2 of attempt k at a pass. A new item is held, and the item is bound, unless the attempt is void: then its blocks are spent. -/
def Board.hold (rid : Bytes) (s : items.Seen) (k : ℕ) (void : Bool) (b : Board) (x : (Option Ident × Ident) × ℕ) : Board :=
  let g := ((s.g.val.find? (·.1.val = x.1.2.2)).map (bytes ·.2.val)).getD []
  let b := if x.1.1 = none then { b with items := b.items ++ [⟨x.1.2, rid, x.2, g, .free⟩] } else b
  if void ∧ 0 < x.2 then (b.spend x.1.2 []).1
  else (placeOf b.items x.1.2).elim b fun i =>
    { b with items := b.items.modify i fun h => { h with state := if void then .free else .bound (bytes s.digest.val, k) } }
/-- An item or an attempt has the last digest g. -/
def Board.Knows (b : Board) (g : Bytes) : Prop :=
  (∃ h ∈ b.items, h.id.1 = g) ∨ (∃ a ∈ b.ready, a.key.1 = g) ∨ (∃ f ∈ b.current, f.of.key.1 = g) ∨ ∃ f ∈ b.ahead, f.of.key.1 = g
/-- The pass of the batch in work. Its attempts start after the older ones, in rising order. -/
def Board.pass (b : Board) (w : coordinator.Work) (s : items.Seen) : Board :=
  let g := bytes s.digest.val
  let all := s.attempts.val.zipIdx
  let b' := all.foldl (fun b a => (((named w.order)[a.2]!.zip (namesOf w.order g a.2)).zipIdx).foldl (Board.hold (bytes w.rid.val) s a.2 a.1.1) b) b
  { b' with
    work := none, ended := some (g, all.flatMap fun a => namesOf w.order g a.2),
    ready := ((all.filter (!·.1.1)).map fun a => ⟨(g, a.2), namesOf w.order g a.2, nats a.1.2.val⟩).reverse ++ b.ready,
    counts := { b.counts with void := b.counts.void + (all.filter (·.1.1)).length } }

/-! ## Claims -/
def FitDue (p : profile.Profile) (a : Due) : Prop := a.names.length = 1 + p.stages.val ∧ a.difference.length = 1536
def FitLive (p : profile.Profile) (x : coordinator.Live) : Prop := FitDue p (due x.of) ∧ FitView x.view ∧ x.common.val.length ≤ 2 ^ 13 ∧
  (x.«private».val = [] ∨ Sizes (strings x.«private».val) (T p) 64)
/-- The lengths and ranges that all calls keep. -/
structure FitCoordinator (c : Coordinator) : Prop where
  group : FitGroup c.group
  key : c.key.set = .MlDsa65 ∧ c.key.a = c.group.a ∧ IsPublic c.key (bytes c.group.pk.val)
  limits : IsLimits c.limits c.group.profile (tOf c.group)
  roles : IsRoles c.group.profile c.roles
  approvers : Approve c.group.profile c.roles.signers.val c.approvers.val
  asked : c.asked.1.val ≤ c.spent.val.length ∧ c.asked.2.val ≤ c.dropped.val.length
  parts : ∀ h ∈ (board c).items, h.part ≤ c.group.profile.stages.val
  ready : ∀ a ∈ (board c).ready, FitDue c.group.profile a
  current : ∀ x ∈ c.current, FitLive c.group.profile x
  ahead : ∀ x ∈ c.ahead, FitLive c.group.profile x ∧ x.sent.val = 0
  macs : (board c).macs = [] ∨ (board c).macs.length = T c.group.profile ∧ ∀ m ∈ (board c).macs, m.length ≤ 1024
  work : ∀ w ∈ c.work, (named w.order).length ≤ 64 ∧ ∀ a ∈ named w.order, a.length = 1 + c.group.profile.stages.val
  ended : ∀ x ∈ (board c).ended, x.2.length ≤ 448
/-- Five lists have under 2^30 entries together, the step in flight lies under 2^30, and the sum of the counts lies under 2^62. -/
def Room (b : Board) : Prop :=
  b.items.length + b.spent.length + b.dropped.length + b.ready.length + b.closing.length < 2 ^ 30 ∧ (∀ f ∈ b.current, f.sent < 2 ^ 30) ∧
  b.counts.started + b.counts.tried + b.counts.blocks + b.counts.nonces + b.counts.released + b.counts.void < 2 ^ 62
/-- An attempt whose release was asked for holds g of its nonce. -/
def Armed (c : Coordinator) (b : Board) : Prop := ∀ f ∈ b.current, c.group.profile.stages.val + 1 < f.sent → 1280 ≤ f.g.length
/-- c' is c with the board b. -/
def Becomes (c c' : Coordinator) (b : Board) : Prop := Same c c' ∧ FitCoordinator c' ∧ board c' = b
/-- The result of a call in signing. -/
def Turns (c : Coordinator) (s : Except Abort Next × Board) (r : core.result.Result coordinator.Turn Abort) (c' : Coordinator) : Prop :=
  Matches (fun t n => turn t = n) r s.1 ∧ Becomes c c' s.2

variable [X : nunatak_cores.Ext]

/-- **A new coordinator** knows no item. It refuses (Order) terms and sets that do not fit the key. -/
def Founds : Prop := Words64 → ∀ g terms setup (S P A : U32), FitGroup g → Coordinator.new g terms setup S P A ⦃ r =>
  if Serves terms g.profile ∧ terms.holders = g.holders ∧ Approve g.profile S.val A.val ∧ Admitted g.profile S.val P.val then
    ∃ c, r = .Ok c ∧ FitCoordinator c ∧ c.group = g ∧ c.terms = terms ∧ c.setup = setup ∧ c.roles.signers = S ∧ c.roles.preparers = P ∧
      c.approvers = A ∧ c.look_ahead = true ∧
      board c = ⟨[], [], [], (0, 0), none, [], none, none, none, none, false, [], none, [], ⟨0, 0, 0, 0, 0, 0⟩⟩
  else r = .Err .Order ⦄

/-- **Signing.** begin, resume, approved and round return on all bytes, with the messages, the refusal and the board of the
specification. round needs g of the nonce once a release was asked for (Armed). -/
def Coordinates : Prop := Words64 → ∀ c, FitCoordinator c → Room (board c) →
  (∀ ctx M : Slice U8, Coordinator.begin c ctx M ⦃ r c' => Turns c ((board c).begin c (bytes ctx.val) (bytes M.val)) r c' ⦄) ∧
  Coordinator.resume c ⦃ r c' => Turns c ((board c).resume c) r c' ⦄ ∧
  ∀ answers : Slice (alloc.vec.Vec U8), Coordinator.impl.approved c answers ⦃ r c' => Turns c ((board c).approve c (strings answers.val)) r c' ⦄ ∧
    (Armed c (board c) → Coordinator.round c answers ⦃ r c' => Turns c ((board c).round c (strings answers.val)) r c' ⦄)

/-- **A signature that round gives passes the stock verifier**, on the μ that the board holds. -/
def Verified : Prop := ∀ c (b : Board) answers sig, (b.round c answers).1 = .ok (.signed sig) →
  ∃ mu ∈ b.mu, verifyMu ml65 real used (bytes c.group.pk.val) mu sig = some true

/-- **Batches.** ask, fail and discard return. request refuses while a batch is in work, on a count out of range (Order), on salts of
another form (Malformed) and with no room (Order, which leaves the
board cleared and may drop items), and else goes on as Watch::new answers. batch goes on as the watch answers, and fails (Used) at a last digest that
it knows. -/
def Hosts : Prop := Words64 → ∀ c, FitCoordinator c → Room (board c) →
  Coordinator.ask c ⦃ r c' => strings r.val = ((board c).ask c).1 ∧ Becomes c c' ((board c).ask c).2 ⦄ ∧
  Coordinator.fail c ⦃ c' => Becomes c c' (board c).fail ⦄ ∧ Coordinator.discard c ⦃ c' => Becomes c c' (board c).discard ⦄ ∧
  (∀ (n : Usize) (salts : Slice (alloc.vec.Vec U8)),
    if c.work.isSome ∨ n.val = 0 ∨ 64 < n.val then Coordinator.request c n salts ⦃ r c' => r = .Err .Order ∧ c' = c ⦄
    else if ¬ Sizes (strings salts.val) (preparing c.group.profile) 64 then Coordinator.request c n salts ⦃ r c' => r = .Err .Malformed ∧ c' = c ⦄
    else if ¬ (board c).cleared.Roomy c n.val then Coordinator.request c n salts ⦃ r c' => r = .Err .Order ∧ Becomes c c' ((board c).cleared.shed c n.val) ⦄
    else ∃ o request names g, Asks c n.val (strings salts.val) o request names g ∧
      let b := { (board c).cleared with items := (carry (1 + c.group.profile.stages.val) (board c).cleared.items n.val).1 }
      (∀ w rid, batch.Watch.new c.group c.terms request o names g = .ok (.Ok w) → batch.Watch.impl.rid w = .ok rid →
        Coordinator.request c n salts ⦃ r c' =>
          (∃ m, r = .Ok m ∧ bytes m.val = requestBytes request) ∧ Becomes c c' { b with work := some ⟨some w, o, rid⟩ } ⦄) ∧
      ∀ e, batch.Watch.new c.group c.terms request o names g = .ok (.Err e) → Coordinator.request c n salts ⦃ r c' =>
        r = .Err e ∧ Becomes c c' b.fail ⦄) ∧
  ∀ messages, match c.work.bind fun w => w.watch.map (w, ·) with
    | none => Coordinator.batch c messages ⦃ r c' => r = .Err .Order ∧ c' = c ⦄
    | some (w, watch) => ∀ answer watch', batch.Watch.round watch messages = .ok (answer, watch') → match answer with
      | .Err e => Coordinator.batch c messages ⦃ r c' => r = .Err e ∧ Becomes c c' (board c).fail ⦄
      | .Ok replies => ∀ seen, batch.Watch.seen watch' c.group = .ok seen → match seen with
        | none => Coordinator.batch c messages ⦃ r c' => r = .Ok (replies, false) ∧
            Becomes c c' { board c with work := some { w with watch := some watch' } } ⦄
        | some s => if (board c).Knows (bytes s.digest.val) then
            Coordinator.batch c messages ⦃ r c' => r = .Err .Used ∧ Becomes c c' (board c).fail ⦄
          else FitSeen w.order s → Coordinator.batch c messages ⦃ r c' => r = .Ok (replies, true) ∧ Becomes c c' ((board c).pass w s) ⦄

end Refine.NunatakCores
