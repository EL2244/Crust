import Refine.GlazeLasting.Statement.Request
import Refine.GlazeLasting.Statement.Session
import Refine.GlazeLasting.Statement.Strings
/-! # A pool at a member (section 9 of specs/glaze-lasting.md)

A step takes the reply to a round, and gives a refusal or the next message and state. It has no value if a draw does not end. -/
noncomputable section
namespace Refine.GlazeLasting.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Common (Bytes)
open Mldsa (read)
open Glaze (F Four Runs Words64 Holds Small cshake stream two eight four fourOf ip text strs)
open GlazeJoined (Setting Key Tested Words blockNode context cut fixing hedge keyWith leafNode levels setting zeros)
open MoulinUnaided.Wire (Awaits Chan Coin Coins CoinsIs Landed Prep Round TossesIs calls encode packMod tossName tossing uncommit)

/-! ## The state -/

/-- A pool at the member of a place: the round whose reply comes next, the channel with the round that it awaits, coins, the openings of the own
pieces, the bytes behind List and the draws, and what the rounds have left. -/
structure Run where
  ask : Ask
  (load place round : ℕ)
  ch : Chan
  waiting : Option Round
  coins : Coins
  rnds : List Bytes
  later : Bytes × Bytes
  pairs : Option Pairs
  session : Option Sess
  program : Option Program
  pieces : Bytes
  e : List F
  mu : List Four
  (seeds caps leaves : List Bytes)
  (list roots early halves : Bytes)
  secrets : Bytes × Bytes
  toss : Option Bytes
  record : Option Record
inductive Next | send (y : Bytes) | write (w : Write) | ready
/-- A refusal of the channel, under the name Engine. -/
def engine {α : Type} (x : Except MoulinUnaided.Wire.Abort α) : Except error.Abort α := x.mapError .Engine

/-- Round 0, on the caller's request a, the task that came, the count and 64 fresh bytes. -/
def start [Ext] (Γ : Setting) (κ : Key) (l : Loaded) (a : Ask) (task : Bytes) (count : ℕ) (fresh : Bytes) : Except error.Abort (Run × Bytes) := do
  let μ ← Member.of Γ κ
  need (task = encode (a.task cshake)) .Task
  need (a.key = κ.group ∧ a.sn = Γ.sn ∧ a.set = κ.set ∧ l.store.name = a.store ∧ a.form = params.Form.LATE ∧ (a.tossed ↔ κ.form.1 = 4)) .Task
  need (l.keys = μ.digest) .Task
  l.admits l.load a.set
  need (Merged.InRange (κ.kappa.toList.take 128)) .Task
  need (∃ x ∈ fresh, x ≠ 0) .Bytes
  let f := stream cshake "glaze-lasting/pool-coins" [hedge cshake κ 16 (task ++ eight count) fresh]
  let coins : Coins := ⟨read f 0 64, read f 64 64, fun _ => none⟩
  let π := Pairs.of μ a.set
  let ch := a.channel cshake π.place ((μ.keysOn "glaze-joined/engine-pair" a.set)[·]!) true
  let r : Round := ⟨a.fields 0, [← engine (coins.nonce calls (a.task cshake))]⟩
  pure ({ ask := a, load := l.load, place := π.place, round := 0, ch := ch.sent, waiting := some r, coins, rnds := []
          later := (read f 128 64, read f 192 64), pairs := some π, session := none, program := none, pieces := [], e := []
          mu := .replicate a.L.blocks 0, seeds := .replicate a.L.blocks (zeros 32), caps := [], leaves := [], list := [], roots := []
          early := zeros 64, halves := [], secrets := (zeros 32, zeros 32), toss := none, record := none }, ch.message calls r)

namespace Run
variable (ρ : Run)
def sid : Bytes := ρ.ch.sid
def last : Bytes := ρ.ch.dg
def size : ℕ := ρ.ask.set.length
def party : ℕ := ρ.ask.set[ρ.place]!
/-- A reply is due, or Multiply is. -/
def Due : Prop := ρ.waiting ≠ none
def Owes : Prop := ρ.waiting = none ∧ ρ.round = 5
/-- The seed, the cap and the padded shares of block b go. -/
def wipe (b : ℕ) : Run :=
  { ρ with seeds := ρ.seeds.set b (zeros 32), mu := ρ.mu.set b 0, caps := ρ.caps.set b []
           e := ρ.e.mapIdx fun k x => if k / ρ.ask.L.per = b then 0 else x }
/-- The 48 bytes that place j listed for block b. -/
def entryOf (entries : Bytes) (j b : ℕ) : Bytes := (entries.drop (ρ.ask.entry * j + 48 * b)).take 48
def block (κ : Key) (b : ℕ) : Merged.Block := ⟨context ρ.sid ρ.party b, ρ.seeds[b]!, κ.kappa.toList.take 128⟩

/-! ## List and Roots -/
variable (R : Relation.Fns) (κ : Key)
def leavesOf (b : ℕ) : Option (List Bytes) := do
  let x := ρ.block κ b; let first := b * ρ.ask.L.per
  let held ← (List.range' first ρ.ask.L.per).mapM fun k =>
    (fixing cshake x.context x.seed k).map fun f => (⟨f.a, (f.j, f.j'), ρ.e[k]!, ρ.mu[b]!⟩ : Merged.Leaf)
  if ρ.ask.tossed then Merged.leaves cshake Argue.tossed x first held else Merged.leaves cshake Argue.plain x first held
/-- The node of block b, the half or the cap that stays, and the digests of the leaves. -/
def node (b : ℕ) : Option (Bytes × Bytes × Bytes) := do
  let x := ρ.block κ b
  let l ← ρ.leavesOf κ b
  let top := Glaze.root (levels (leafNode cshake 48 x.context) 48 l)
  if ρ.ask.tossed then
    let d ← R.digest x (ρ.entryOf ρ.roots ρ.place b) (← Merged.coefficients cshake ρ.early x.context)
    let half := Tossed.half cshake x.context d top
    pure (Tossed.node cshake x.context half (Tossed.callSecret cshake x.context x.seed), half, l.flatten)
  else
    let (d, cap) ← R.commit x
    pure (blockNode cshake 48 x.context d top, cap, l.flatten)
def listing : Option (Bytes × Run) := do
  let x ← (List.range ρ.ask.L.blocks).mapM (ρ.node R κ)
  let kept := x.map (·.2.1)
  pure (x.flatMap (·.1) ++ Strings.tossCommit cshake ρ.sid ρ.party ρ.secrets.1,
    { ρ with leaves := x.map (·.2.2), caps := if ρ.ask.tossed then ρ.caps else kept, halves := if ρ.ask.tossed then kept.flatten else [] })
def rooting : Option (Bytes × Run) := do
  let x ← (List.range ρ.ask.L.blocks).mapM fun b => R.root (ρ.block κ b)
  pure (x.flatMap (·.1) ++ Tossed.earlyCommit cshake ρ.sid ρ.party ρ.secrets.2, { ρ with caps := x.map (·.2) })
/-- Each secret opens the last 64 bytes of the entry of its place. -/
def opens (commit : Bytes → ℕ → Bytes → Bytes) (entries secrets : Bytes) : Except error.Abort Unit :=
  need (∀ j < ρ.size, commit ρ.sid ρ.ask.set[j]! (cut 32 ρ.size secrets)[j]! = (cut ρ.ask.entry ρ.size entries)[j]!.drop (ρ.ask.entry - 64)) .Opening
/-- The toss seed, on the digest dg before the echo of the secrets. -/
def seed (dg secrets : Bytes) : Except error.Abort Run := do
  ρ.opens (Strings.tossCommit cshake) ρ.list secrets
  pure { ρ with toss := some (Strings.tossSeed cshake ρ.ask.key ρ.ask.sn dg secrets) }
def earlySeed (dg secrets : Bytes) : Except error.Abort Run := do
  ρ.opens (Tossed.earlyCommit cshake) ρ.roots secrets
  pure { ρ with early := Tossed.early cshake ρ.ask.key ρ.ask.sn dg secrets }

/-! ## The rounds -/
variable [Ext] (S : Session.Fns) (l : Loaded) (dg : Bytes) (y : Landed)
/-- The next round leaves. -/
def send (data : List Bytes) : Bytes × Run :=
  let r : Round := ⟨ρ.ask.fields (ρ.round + 1), data⟩
  (ρ.ch.message calls r, { ρ with round := ρ.round + 1, ch := ρ.ch.sent, waiting := some r })
def sends (data : List Bytes) : Next × Run := (ρ.send data).map .send id
/-- Toss n from the pieces that the echo y opens, and the secrets in the echo. -/
def total (n : ℕ) : Except error.Abort (Coin × Bytes) := do
  let x := (List.range ρ.size).map fun j => uncommit calls ρ.sid (ρ.ch.parties.number j) (tossName n)
    ((ρ.pieces.drop (128 * (2 * j + n - 1))).take 128) ((y.entry 0 j).take 64) 64
  need (∀ p ∈ x, p.isSome) .Opening
  pure (⟨ρ.sid, n, le 64 (x.map fun p => number (p.getD [])).sum⟩, (List.range ρ.size).flatMap fun j => (y.entry 0 j).drop 64)
/-- Round 1. -/
def upload : Go (Next × Run) := do
  let L := ρ.ask.L
  let coins ← (engine (ρ.coins.derive calls ρ.sid) : Except _ _)
  let (pieces, rnds) ← (engine (tossing calls ρ.ch coins [1, 2]) : Except _ _)
  let π ← (due ρ.pairs : Except _ _)
  let (data, σ) ← S.upload l π ρ.ask.plan ρ.sid ρ.last (Draws.key ρ.later.2 ρ.sid)
  let f := stream cshake "glaze-lasting/list" [ρ.later.1, ρ.sid, two ρ.party]
  let x ← (σ.pairs.padP "glaze-lasting/coin-pad" [ρ.sid] ((List.range L.coins).map (σ.slots[L.plain ·]!) ++
    (List.range (4 * L.blocks)).map fun i => σ.slots[L.mu (i / 4) (i % 4)]!) : Option (List F))
  let ρ := { ρ with coins := coins.erase .early, rnds, later := (zeros 64, zeros 64), pairs := none, session := some σ, e := x.take L.coins
                    mu := (List.range L.blocks).map fun b => four (x.drop (L.coins + 4 * b))
                    seeds := (List.range L.blocks).map fun b => read f (64 + 32 * b) 32, secrets := (read f 0 32, read f 32 32) }
  let (entry, ρ) ← (if ρ.ask.tossed then ρ.rooting R κ else ρ.listing R κ : Option (Bytes × Run))
  pure (ρ.sends (pieces :: entry :: data))
/-- Round 2: the own piece of toss 1, with the secret of the early toss or of Toss. -/
def uploaded : Go (Next × Run) := do
  let (_, σ) ← S.uploaded (← (due ρ.session : Except _ _)) l dg y 2
  let ρ := { ρ with session := some σ, pieces := y.common.getD 0 [] }; let s := ρ.secrets
  pure (if ρ.ask.tossed then { ρ with roots := y.common.getD 1 [], secrets := (s.1, zeros 32) }.sends [ρ.rnds[0]! ++ s.2]
    else { ρ with list := y.common.getD 1 [], secrets := (zeros 32, s.2) }.sends [ρ.rnds[0]! ++ s.1])
/-- Round 3. -/
def project : Go (Next × Run) := do
  let (coin, secrets) ← (ρ.total y 1 : Except _ _)
  let ρ ← (if ρ.ask.tossed then ρ.earlySeed dg secrets else ρ.seed dg secrets : Except _ _)
  let (data, σ) ← S.project (← (due ρ.session : Except _ _)) coin
  let ρ := { ρ with session := some σ }
  if ρ.ask.tossed then
    let (entry, ρ) ← (ρ.listing R κ : Option (Bytes × Run))
    pure (ρ.sends (entry :: data))
  else pure (ρ.sends data)
/-- Round 4: the own piece of toss 2, in the tossed form with the secret of Toss. -/
def projected : Go (Next × Run) := do
  let (_, σ) ← S.projected (← (due ρ.session : Except _ _)) y ρ.ask.tossed.toNat
  let ρ := { ρ with session := some σ }; let s := ρ.secrets
  pure (if ρ.ask.tossed then { ρ with list := y.common.getD 0 [], secrets := (zeros 32, s.2) }.sends [ρ.rnds[1]! ++ s.1] else ρ.sends [ρ.rnds[1]!])
/-- Round 5. -/
def testing : Go (Next × Run) := do
  let (coin, secrets) ← (ρ.total y 2 : Except _ _)
  let ρ ← (if ρ.ask.tossed then ρ.seed dg secrets else pure ρ : Except _ _)
  let (data, σ) ← S.early (← (due ρ.session : Except _ _)) l coin ρ.last
  pure ({ ρ with session := some σ }.sends data)
/-- The next round of openings of the program p, or the end. -/
def opening (p : Program) : Next × Run := match p.next with
  | some x => { ρ with program := some p }.sends [packMod (Prep.pending calls ρ.ch x)]
  | none => (.ready, { ρ with program := none, record := some p.record })
def multiplied : Go (Next × Run) := do
  let (x, σ) ← S.multiplied (← (due ρ.session : Except _ _)) y 0
  let p ← (Program.start ρ.ask.L ρ.ask.far σ.slots σ.squares (ρ.place = 0) x : Except _ _)
  pure ({ ρ with session := some σ }.opening p)
/-- The reply to the open round. last names the pool before this one. -/
def take (last : Option Bytes) (reply : Bytes) : Go (Next × Run × Loaded) := do
  let (y, ch) ← (engine (MoulinUnaided.Wire.due ρ.waiting >>= (ρ.ch.receive calls · reply)) : Except _ _)
  (need (0 < ρ.round ∨ last ≠ some ch.sid) .State : Except _ _)
  let dg := ρ.last; let ρ := { ρ with ch, waiting := none }
  let on (x : Go (Next × Run)) : Go (Next × Run × Loaded) := (fun x => (x.1, x.2, l)) <$> x
  match ρ.round with
  | 0 => on (ρ.upload R κ S l)
  | 1 => on (ρ.uploaded S l dg y)
  | 2 => on (ρ.project R κ S dg y)
  | 3 => on (ρ.projected S y)
  | 4 => on (ρ.testing S l dg y)
  | 5 => do
    let ((w, l), σ) ← S.testEarly (← (due ρ.session : Except _ _)) l dg y 0
    pure (.write w, { ρ with session := some σ }, l)
  | 6 => on (ρ.multiplied S y)
  | _ => on do pure (ρ.opening ((← (due ρ.program : Except _ _)).take (y.values Moulin.P 0)))
/-- Round 6, once the marks are written. -/
def multiply : Go (Bytes × Run) := do
  let (data, σ) ← S.multiply (← (due ρ.session : Except _ _)) l
  pure ({ ρ with session := some σ }.send data)
end Run

structure Fns where
  take : Run → Key → Loaded → Option Bytes → Bytes → Go (Next × Run × Loaded)
  multiply : Run → Loaded → Go (Bytes × Run)
def spec [Ext] (R : Relation.Fns) (S : Session.Fns) : Fns := ⟨fun ρ κ l => ρ.take R κ S l, fun ρ l => ρ.multiply S l⟩

/-! ## Rust's values as those of the text -/

/-- What each round has left, with its lengths. -/
structure Run.Fine (ρ : Run) : Prop where
  place : ρ.place < ρ.size
  ch : ρ.ch.parties = ⟨false, ρ.ask.indices, 0⟩ ∧ ρ.ch.place = ρ.place ∧ ρ.ch.party ∧ (ρ.round ≠ 0 → ρ.ch.task = none)
  waiting : ∀ r ∈ ρ.waiting, r.fields = ρ.ask.fields ρ.round ∧ ρ.record = none
  blocks : ρ.seeds.length = ρ.ask.L.blocks ∧ ρ.mu.length = ρ.ask.L.blocks
  first : ρ.round = 0 → ρ.coins.st ≠ none ∧ ρ.rnds = [] ∧ ρ.e = [] ∧ ρ.caps = [] ∧ ρ.session = none ∧
    ∃ π ∈ ρ.pairs, π.set = ρ.ask.set ∧ π.place = ρ.place
  upload : 1 ≤ ρ.round → ρ.rnds.length = 2 ∧ ρ.e.length = ρ.ask.L.coins ∧ ρ.caps.length = ρ.ask.L.blocks ∧
    ∃ σ ∈ ρ.session, σ.plan = ρ.ask.plan ∧ σ.pairs.set = ρ.ask.set ∧ σ.pairs.place = ρ.place ∧ σ.load = ρ.load
  leaves : if (if ρ.ask.tossed then 3 else 1) ≤ ρ.round then ρ.leaves.length = ρ.ask.L.blocks ∧ (∀ x ∈ ρ.leaves, x.length = 48 * ρ.ask.L.per) ∧
    ρ.halves.length = if ρ.ask.tossed then 48 * ρ.ask.L.blocks else 0 else ρ.leaves = [] ∧ ρ.halves = []
  heard : 2 ≤ ρ.round → ρ.pieces.length = 256 * ρ.size ∧ (if ρ.ask.tossed then ρ.roots else ρ.list).length = ρ.size * ρ.ask.entry
  listed : 4 ≤ ρ.round → ρ.list.length = ρ.size * ρ.ask.entry
  toss : ρ.toss ≠ none ↔ (if ρ.ask.tossed then 5 else 3) ≤ ρ.round
  program : 7 ≤ ρ.round → ρ.record = none → (∀ σ ∈ ρ.session, σ.stage = 8) ∧
    ∃ p ∈ ρ.program, p.L = ρ.ask.L ∧ p.round + 7 = ρ.round ∧ p.round ≤ p.L.rounds
  record : ρ.record ≠ none → 7 ≤ ρ.round
structure Reads (r : pool.Run) (ρ : Run) : Prop where
  (request : RequestIs r.request ρ.ask) (numbers : r.load.id = ρ.load ∧ r.place.val = ρ.place ∧ r.round.val = ρ.round)
  (channel : ChanIs r.channel ρ.ch) (waiting : ∀ w ∈ ρ.waiting, Awaits r.channel ρ.ch w)
  (coins : CoinsIs r.coins ρ.coins) (tosses : TossesIs ρ.ch r.tosses 1 2 ρ.rnds none) (later : strs r.later.val.val = [ρ.later.1, ρ.later.2])
  (pairs : Option.Rel PairsIs r.pairs ρ.pairs) (session : Option.Rel SessionIs r.session ρ.session)
  (program : Option.Rel ProgramIs r.program ρ.program) (pieces : text r.pieces = ρ.pieces)
  (e : Holds r.listed.e.val ρ.e) (mu : r.listed.mu.val.map fourOf = ρ.mu ∧ ∀ x ∈ r.listed.mu.val, Words x.val)
  (kept : strs r.listed.seeds.val = ρ.seeds ∧ owned r.listed.caps.val = ρ.caps ∧ owned r.listed.leaves.val = ρ.leaves)
  (heard : text r.listed.list = ρ.list ∧ text r.listed.roots = ρ.roots ∧ bytes r.listed.early.val = ρ.early ∧ text r.listed.halves = ρ.halves)
  (secrets : strs r.listed.secrets.val = [ρ.secrets.1, ρ.secrets.2]) (toss : r.toss.map (bytes ·.val) = ρ.toss)
  (record : Option.Rel (RecordIs · ρ.ask.L ·) r.record ρ.record)
  (idle : r.channel.crs_seed = none ∧ (ρ.waiting = none → r.channel.waiting = none))
  (erased : ρ.coins.st = none → r.coins.secret.val = [] ∧ r.coins.string.val = [])
def RunIs (r : pool.Run) (ρ : Run) : Prop := Reads r ρ ∧ ρ.Fine
def NextIs : pool.Next → Next → Prop
  | .Send x, .send y => text x = y | .Write x, .write y => IsWrite x y | .Ready, .ready => True | _, _ => False
/-- The store is that of the pool's load and, once a session stands, of its party. -/
def Run.On (ρ : Run) (l : Loaded) : Prop := l.load = ρ.load ∧ (ρ.session ≠ none → l.store.party = ρ.party)
/-- A step keeps request, load, place and spent groups, and all that blocks read once the toss seed stands. -/
def Run.Keeps (ρ ρ' : Run) : Prop := ρ'.ask = ρ.ask ∧ ρ'.load = ρ.load ∧ ρ'.place = ρ.place ∧
  ρ'.session.map (·.spent) = some (ρ.session.elim 0 (·.spent)) ∧ (ρ.toss ≠ none →
    (ρ'.sid, ρ'.toss, ρ'.e, ρ'.mu, ρ'.seeds, ρ'.caps, ρ'.leaves, ρ'.list, ρ'.roots, ρ'.early, ρ'.halves) =
      (ρ.sid, ρ.toss, ρ.e, ρ.mu, ρ.seeds, ρ.caps, ρ.leaves, ρ.list, ρ.roots, ρ.early, ρ.halves))
/-- After a message a reply is due, after marks Multiply is due, and a ready pool has its record and a ready session. -/
def Run.Then (ρ : Run) (l : Loaded) (x : Next × Run × Loaded) : Prop := ρ.Keeps x.2.1 ∧ x.2.1.On x.2.2 ∧ match x.1 with
  | .send _ => x.2.1.Due ∧ x.2.2 = l
  | .write w => x.2.1.Owes ∧ ∃ parties failed, (w, x.2.2) = l.mark parties failed
  | .ready => x.2.1.record ≠ none ∧ x.2.2 = l ∧ ∀ σ ∈ x.2.1.session, σ.stage = 8

/-- **The start and the small calls.** A key that serves the group belongs to its set and meets GlazeJoined.Tested. A group in another form is refused. -/
class Starts [Ext] : Prop where
  start : ∀ {g A Φ L l q a} (K : glaze_joined.keys.Key) ν (task : Slice U8) count fresh, Built g A Φ →
    ((keyWith K ν).Serves (setting g A Φ) → K.id ∈ K.set.val) → ((keyWith K ν).Serves (setting g A Φ) → Tested g.row K) → IsLoaded L l → RequestIs q a →
    pool.Run.start g K L q task count fresh ⦃ r => Alike (fun x y => RunIs x.1 y.1 ∧ text x.2 = y.2) r
      (start (setting g A Φ) (keyWith K ν) l a (bytes task.val) count.val (bytes fresh.val)) ⦄
  other : ∀ g (K : glaze_joined.keys.Key) b L q task count fresh, ¬ Bare g.row.form → K.serves g = .ok b →
    pool.Run.start g K L q task count fresh = .ok (.Err .Task)
  names : ∀ {r ρ}, RunIs r ρ → r.sid ⦃ x => bytes x.val = ρ.sid ⦄ ∧ r.last ⦃ x => bytes x.val = ρ.last ⦄
  block : ∀ {r ρ} (K : glaze_joined.keys.Key) ν (b : Usize), RunIs r ρ → Small 31 (ip K.tested.kappa) → b.val < ρ.ask.L.blocks →
    r.block K b ⦃ x => Relation.blockOf x = ρ.block (keyWith K ν) b.val ⦄
  entryOf : ∀ {r ρ} (x : Slice U8) (j b : Usize), RunIs r ρ → x.length = ρ.size * ρ.ask.entry → j.val < ρ.size → b.val < ρ.ask.L.blocks →
    r.entry_of x j b ⦃ y => bytes y.val = ρ.entryOf (bytes x.val) j.val b.val ∧ y.length = 48 ⦄
/-- **The rounds**, on all replies. After a refusal the store is as it was, and the pool is not read again. -/
class Laws [Ext] (O : outParam Fns) : Prop where
  take : ∀ {r ρ L l} (K : glaze_joined.keys.Key) ν last (y : Slice U8), RunIs r ρ → ρ.Due → IsLoaded L l → ρ.On l → Small 31 (ip K.tested.kappa) →
    Runs (r.take K L last y) (O.take ρ (keyWith K ν) l (last.map (bytes ·.val)) (bytes y.val)).run fun x z =>
      Alike (fun n v => NextIs n v.1 ∧ RunIs x.2.1 v.2.1 ∧ IsLoaded x.2.2 v.2.2 ∧ ρ.Then l v) x.1 z ∧ ∀ e, z = .error e → x.2.2 = L
  multiply : ∀ {r ρ L l}, RunIs r ρ → ρ.Owes → IsLoaded L l → Runs (r.multiply L) (O.multiply ρ l).run fun x z =>
    Alike (fun m v => text m = v.1 ∧ RunIs x.2 v.2 ∧ ρ.Keeps v.2 ∧ v.2.Due) x.1 z

/-- **Requests, starts and rounds are those of the text**, on the laws of the layers below. -/
def RequestsClaim : Prop := ∀ [Ext], Words64 → ∀ [Layout.Laws] [Session.Base], Requests
def StartsClaim : Prop := ∀ [Ext], Words64 → ∀ [Requests] [Streams.Laws] [Store.Laws] [Relation.Leaves], Starts
def Claim : Prop := ∀ [Ext], Words64 → ∀ R S [Requests] [Layout.Laws] [Program.Laws] [Streams.Laws] [Strings.Laws] [Tossed.Laws] [Relation.Leaves]
  [Relation.Proves R] [Relation.Fixes R] [Session.Base] [Session.Laws S], Laws (spec R S)

end Refine.GlazeLasting.Pool
