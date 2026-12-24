import Refine.GlazeLevers.Statement.Request
import Refine.GlazeSamples.Statement.Pool
import Refine.GlazeLasting.Statement.Strings
/-! # A pool at a member (section 5 of specs/glaze-lasting-levers.md)

A step takes the reply to a round, and gives a refusal or the next message and state. It has no value if a draw does not end. -/
noncomputable section
namespace Refine.GlazeLevers.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers Classical
open GlazeLasting (Alike Built ChanIs Draws.key Go Member Member.of Merged.Block Merged.Leaf Pairs Pairs.of PairsIs Streams.Laws Strings.Laws Strings.front
  Strings.tossCommit Strings.tossSeed Write due need outcome)
open GlazeSamples (IsLoaded IsWrite Load.Laws Loaded)
open GlazeSamples.Pool (nodeOf rowOf)
open Common (Bytes)
open Mldsa (read)
open Glaze (F Four Runs Words64 Holds Small cshake stream two eight four fourOf ip text strs)
open GlazeLasting.Pool (engine)
open GlazeJoined (Setting Key Tested Words blockNode context cut fixing hedge keyWith leafNode levels setting zeros)
open MoulinUnaided.Wire (Awaits Chan Coin Coins CoinsIs Field Form Fits Landed Parties Prep Round TossesIs calls encode len packMod readMod tossName tossing uncommit)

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
  chain : Chain
  programs : List (Option Program)
  (tossed pieces : Bytes)
  e : List F
  mu : List Four
  (seeds leaves : List Bytes)
  (list secret : Bytes)
  toss : Option Bytes
  ready : List (Option (Record × Bytes))
  spare : List F
inductive Next | send (y : Bytes) | write (w : Write) | ready

/-- Round 0, on the caller's request a, the task that came, the count and 64 fresh bytes. -/
def start [Ext] (Γ : Setting) (κ : Key) (l : Loaded) (a : Ask) (task : Bytes) (count : ℕ) (fresh : Bytes) : Except glaze_lasting.error.Abort (Run × Bytes) := do
  let μ ← Member.of Γ κ
  need (task = encode (a.task cshake)) .Task
  need (a.key = κ.group ∧ a.sn = Γ.sn ∧ a.set = κ.set ∧ l.store.name = a.store ∧ a.form = glaze_lasting_samples.params.Form.SAMPLES ∧ κ.form = (1, 192)) .Task
  need (a.row = rowOf Γ) .Task
  need (l.keys = μ.digest) .Task
  l.admits l.load a.set
  need (∃ x ∈ fresh, x ≠ 0) .Bytes
  let f := stream cshake "glaze-samples/pool-coins" [hedge cshake κ 16 (task ++ eight count) fresh]
  let coins : Coins := ⟨read f 0 64, read f 64 64, fun _ => none⟩
  let π := Pairs.of μ a.set
  let ch := a.channel cshake π.place ((μ.keysOn "glaze-joined/engine-pair" a.set)[·]!) true
  let r : Round := ⟨a.fields 0, [← engine (coins.nonce calls (a.task cshake))]⟩
  pure ({ ask := a, load := l.load, place := π.place, round := 0, ch := ch.sent, waiting := some r, coins, rnds := []
          later := (read f 128 64, read f 192 64), pairs := some π, session := none, chain := .start a.L a.ahead
          programs := .replicate a.L.blocks none, tossed := zeros 64, pieces := [], e := []
          mu := .replicate a.L.blocks 0, seeds := .replicate a.L.blocks (zeros 32), leaves := [], list := []
          secret := zeros 32, toss := none, ready := .replicate a.L.blocks none, spare := [] }, ch.message calls r)

namespace Run
variable (ρ : Run)
def sid : Bytes := ρ.ch.sid
def last : Bytes := ρ.ch.dg
def size : ℕ := ρ.ask.set.length
def party : ℕ := ρ.ask.set[ρ.place]!
/-- A reply is due, Multiply is, or all blocks are ready. -/
def Due : Prop := ρ.waiting ≠ none
def Owes : Prop := ρ.waiting = none ∧ ρ.round + 1 = ρ.ask.multiply
def Over : Prop := ρ.chain.Empty ∧ ¬ ρ.chain.Waits
/-- The opened values and the digest of a ready block. -/
def ofBlock (b : ℕ) : Except glaze_lasting.error.Abort (Record × Bytes) := due ρ.ready[b]!
/-- The seed and the padded shares of block b go. -/
def wipe (b : ℕ) : Run :=
  { ρ with seeds := ρ.seeds.set b (zeros 32), mu := ρ.mu.set b 0
           e := ρ.e.mapIdx fun k x => if k / ρ.ask.L.per = b then 0 else x }
/-- The 48 bytes that place j listed for block b. -/
def kept (j b : ℕ) : Bytes := (ρ.list.drop (ρ.ask.entry * j + 48 * b)).take 48
def block (κ : Key) (b : ℕ) : Merged.Block := ⟨context ρ.sid ρ.party b, ρ.seeds[b]!, κ.kappa.toList.take 128⟩

def places (l : Loaded) (prover b : ℕ) : GlazeSamples.Prover.Places := ⟨l.store.sid, ρ.sid, prover, b⟩

/-! ## List -/
variable (R : GlazeSamples.Prover.Fns) (κ : Key) (l : Loaded)
/-- The node of block b, and the digests of its leaves. -/
def node (b : ℕ) : Option (Bytes × Bytes) := do
  let x := ρ.block κ b; let first := b * ρ.ask.L.per
  let held ← (List.range' first ρ.ask.L.per).mapM fun k =>
    (fixing cshake x.context x.seed k).map fun f => (⟨f.a, (f.j, f.j'), ρ.e[k]!, ρ.mu[b]!⟩ : Merged.Leaf)
  let y ← R.leaves (ρ.places l ρ.party b) l.store.own x first held
  pure (nodeOf x.context (Glaze.root (levels (leafNode cshake 48 x.context) 48 y)), y.flatten)
def listing : Option (Bytes × Run) := do
  let x ← (List.range ρ.ask.L.blocks).mapM (ρ.node R κ l)
  pure (x.flatMap (·.1) ++ Strings.tossCommit cshake ρ.sid ρ.party ρ.secret, { ρ with leaves := x.map (·.2) })
/-- Each secret opens the last 64 bytes of the entry of its place. -/
def Opens (secrets : Bytes) : Prop := ∀ j < ρ.size,
  Strings.tossCommit cshake ρ.sid ρ.ask.set[j]! (cut 32 ρ.size secrets)[j]! = (cut ρ.ask.entry ρ.size ρ.list)[j]!.drop (ρ.ask.entry - 64)

/-! ## The rounds -/
variable [Ext] (S : Session.Fns) (dg : Bytes) (y : Landed)
/-- The next round leaves, with the bytes that ride beside it. -/
def send (data : List Bytes) (beside : Bytes) : Bytes × Run :=
  let r : Round := ⟨ρ.ask.fields (ρ.round + 1), data⟩
  (ρ.ch.message calls r ++ beside, { ρ with round := ρ.round + 1, ch := ρ.ch.sent, waiting := some r })
/-- Round 1. The samples of the engine and the handed messages follow the message on the channel. -/
def upload : Go (Bytes × Run) := do
  let L := ρ.ask.L
  let coins ← (engine (ρ.coins.derive calls ρ.sid) : Except _ _)
  let (pieces, rnds) ← (engine (tossing calls ρ.ch coins [1]) : Except _ _)
  let π ← (due ρ.pairs : Except _ _)
  let ((masks, samples, frames), σ) ← S.upload l π ρ.ask.plan ρ.sid ρ.last (Draws.key ρ.later.2 ρ.sid)
  let f := stream cshake "glaze-samples/list" [ρ.later.1, ρ.sid, two ρ.party]
  let x ← (σ.pairs.padP "glaze-lasting/coin-pad" [ρ.sid] ((List.range L.coins).map (fun k => σ.slots[L.source k L.squares]!) ++
    (List.range (4 * L.blocks)).map fun i => σ.slots[L.mu (i / 4) (i % 4)]!) : Option (List F))
  let ρ := { ρ with coins := coins.erase .early, rnds, later := (zeros 64, zeros 64), pairs := none, session := some σ, e := x.take L.coins
                    mu := (List.range L.blocks).map fun b => four (x.drop (L.coins + 4 * b))
                    seeds := (List.range L.blocks).map fun b => read f (32 + 32 * b) 32, secret := read f 0 32 }
  let (entry, ρ) ← (ρ.listing R κ l : Option (Bytes × Run))
  pure (ρ.send [pieces, entry, masks] (samples ++ frames))
/-- Round 2. The sums enter the digest. The own piece, the secret of Toss and, with a dash, z leave after all tests. -/
def uploaded (beside : Bytes) : Go (Bytes × Run) := do
  let n := ρ.ask.plan.summed ρ.size; let m := ρ.ask.plan.quotients ρ.size ρ.place
  (need (n + m ≤ beside.length) .Form : Except _ _)
  let folded := Chain.fold ρ.last (beside.take n)
  let (_, σ) ← S.uploaded (← (due ρ.session : Except _ _)) l dg y 2 (beside.take n) ((beside.drop n).take m) (beside.drop (n + m))
  let (data, σ) ← (if ρ.ask.hashed then S.project σ folded else pure ([], σ) : Go _)
  pure ({ ρ with ch := { ρ.ch with dg := folded }, session := some σ, pieces := y.common.getD 0 [], list := y.common.getD 1 [], secret := zeros 32 }.send
    ((ρ.rnds[0]! ++ ρ.secret) :: data) [])
/-- The sum of the pieces that the echo y opens, and the secrets in it, on one verdict. -/
def total : Except glaze_lasting.error.Abort (Bytes × Bytes) := do
  let x := (List.range ρ.size).map fun j => uncommit calls ρ.sid (ρ.ch.parties.number j) (tossName 1)
    ((ρ.pieces.drop (128 * j)).take 128) ((y.entry 0 j).take 64) 64
  let secrets := (List.range ρ.size).flatMap fun j => (y.entry 0 j).drop 64
  need ((∀ p ∈ x, p.isSome) ∧ ρ.Opens secrets) .Opening
  pure (le 64 (x.map fun p => number (p.getD [])).sum, secrets)
/-- K3 on the sum z in field i, and the early test on the digest that holds it. -/
def early (i : ℕ) : Go (Bytes × Run) := do
  let (_, σ) ← S.projected (← (due ρ.session : Except _ _)) y i
  let (data, σ) ← S.early σ l ρ.tossed ρ.last
  pure ({ ρ with session := some σ }.send data [])
/-- The toss, and the toss seed on the digest dg before the echo. -/
def tossing' : Go (Bytes × Run) := do
  let (sum, secrets) ← (ρ.total y : Except _ _)
  let ρ := { ρ with tossed := (Coin.stream calls ⟨ρ.sid, 1, sum⟩ 0 0).first 64, toss := some (Strings.tossSeed cshake ρ.ask.key ρ.ask.sn dg secrets) }
  if ρ.ask.hashed then ρ.early l S y 1 else do
    let (data, σ) ← S.project (← (due ρ.session : Except _ _)) ρ.tossed
    pure ({ ρ with session := some σ }.send data [])

/-! ## The chain -/
/-- The values of the coming round: squares under a pad for each block, and then openings and spare sums under one pad. -/
def values : Go Bytes := do
  let σ ← (due ρ.session : Except _ _)
  let L := ρ.ask.L
  let squares ← (ρ.chain.squared.mapM fun b => σ.pairs.padP "glaze-levers/square" [le 4 b, ρ.last] ((L.squarePlaces b).map (σ.products[·]!)) : Option _)
  let next ← (ρ.chain.running.mapM fun x => due (ρ.programs[x.1]! >>= (·.next)) : Except _ _)
  pure (packMod (squares.flatten ++ Prep.pending calls ρ.ch (next.flatten ++ if ρ.chain.round = 1 then L.spareSums σ.slots σ.products else [])))
/-- The programs of the blocks whose squares opened. -/
def begin (σ : Sess) (sums : List F) : Except glaze_lasting.error.Abort (List (Option Program)) :=
  let m := ρ.ask.L.per * ρ.ask.L.sources
  ρ.chain.squared.zipIdx.foldlM (init := ρ.programs) fun v (b, i) =>
    (v.set b ∘ some) <$> Program.start ρ.ask.L ρ.ask.far b σ.slots σ.products (ρ.place = 0) ((sums.drop (m * i)).take m)
/-- Round r of the program of block b, on the values from i on. After the last one the block is ready, on the digest of ρ. -/
def step (sums : List F) (x : Run × ℕ) (y : ℕ × ℕ) : Except glaze_lasting.error.Abort (Run × ℕ) := do
  let (ρ, i) := x; let (b, r) := y; let n := ρ.ask.L.openings r
  let p := (← due ρ.programs[b]!).take ((sums.drop i).take n)
  pure (if r = ρ.ask.L.rounds then { ρ with programs := ρ.programs.set b none, ready := ρ.ready.set b (some (p.record, ρ.last)) }
    else { ρ with programs := ρ.programs.set b (some p) }, i + n)
/-- The programs take their sums, and the next round leaves. If all blocks are ready, the shares of products are erased in its place. -/
def advance (sums : List F) (word : Bool) : Go (Next × Run) := do
  let c := ρ.chain; let L := ρ.ask.L
  let programs ← (ρ.begin (← (due ρ.session : Except _ _)) sums : Except _ _)
  let (ρ, i) ← (c.running.foldlM (step sums) ({ ρ with programs }, L.per * L.sources * c.squared.length) : Except _ _)
  let ρ := { ρ with spare := if c.round = 1 then sums.drop i else ρ.spare, chain := c.advance word }
  if ρ.Over then pure (.ready, { ρ with session := ρ.session.map (·.eraseProducts) }) else do pure ((ρ.send [] (← ρ.values)).map .send id)
/-- A reply of the chain: the sums, the word while a block is unopened, and after Multiply the carries. Sums and word enter the digest. -/
def chained (reply : Bytes) : Go (Next × Run) := do
  let σ ← (due ρ.session : Except _ _)
  let c := ρ.chain; let L := ρ.ask.L
  let n := (44 * c.values L + 7) / 8; let m := if c.Waits then n + 1 else n
  (need (reply.length = m + (if c.round = 0 then ρ.ask.plan.carries ρ.size ρ.place else 0) ∧ Fits [.mod Moulin.P (c.values L)] (reply.take n)) .Form : Except _ _)
  let word : Bool := c.Waits ∧ reply[n]! = 1
  (need (¬ c.Waits ∨ word ∨ reply[n]! = 0 ∧ ¬ c.Empty) .Form : Except _ _)
  let (_, σ) ← (if c.round = 0 then S.multiplied σ (reply.drop m) else pure ((), σ) : Go _)
  { ρ with ch := { ρ.ch with dg := Chain.fold ρ.last (reply.take m) }, session := some σ }.advance (readMod Moulin.P (reply.take n)) word
/-- The bytes of a reply on the channel. -/
def onChannel : ℕ := let on (f : Field → Parties → List Form) := len ((ρ.ask.fields ρ.round).flatMap (f · ρ.ch.parties)); on (·.common) + on (·.own · ρ.place)
/-- The reply to the open round. last names the pool before this one. -/
def take (last : Option Bytes) (reply : Bytes) : Go (Next × Run × Loaded) := do
  let n := ρ.onChannel; let stage := ρ.ask.stage ρ.round
  (need (n = reply.length ∨ (stage = .upload ∨ stage = .chain) ∧ n < reply.length) .Form : Except _ _)
  let (y, ch) ← (engine (MoulinUnaided.Wire.due ρ.waiting >>= (ρ.ch.receive calls · (reply.take n))) : Except _ _)
  (need (0 < ρ.round ∨ last ≠ some ch.sid) .State : Except _ _)
  let dg := ρ.last; let ρ := { ρ with ch, waiting := none }
  let on (x : Go (Bytes × Run)) : Go (Next × Run × Loaded) := (fun x => (.send x.1, x.2, l)) <$> x
  match stage with
  | .nonces => on (ρ.upload R κ l S)
  | .upload => on (ρ.uploaded l S dg y (reply.drop n))
  | .toss => on (ρ.tossing' l S dg y)
  | .project => on (ρ.early l S y 0)
  | .early => do
    let ((w, l), σ) ← S.testEarly (← (due ρ.session : Except _ _)) l dg y 0
    pure (.write w, { ρ with session := some σ }, l)
  | .chain => (fun x => (x.1, x.2, l)) <$> ρ.chained S reply
/-- Multiply, once the marks are written: the bits of products, and the values. -/
def multiply : Go (Bytes × Run) := do
  let (bits, σ) ← S.multiply (← (due ρ.session : Except _ _)) l
  let ρ := { ρ with session := some σ }
  pure (ρ.send [] (bits ++ (← ρ.values)))
end Run

structure Fns where
  take : Run → Key → Loaded → Option Bytes → Bytes → Go (Next × Run × Loaded)
  multiply : Run → Loaded → Go (Bytes × Run)
def spec [Ext] (R : GlazeSamples.Prover.Fns) (S : Session.Fns) : Fns := ⟨fun ρ κ l => ρ.take R κ l S, fun ρ l => ρ.multiply l S⟩

/-! ## Rust's values as those of the text -/

/-- What each round has left, with its lengths. -/
structure Run.Fine (ρ : Run) : Prop where
  place : ρ.place < ρ.size
  ch : ρ.ch.parties = ⟨false, ρ.ask.indices, 0⟩ ∧ ρ.ch.place = ρ.place ∧ ρ.ch.party ∧ (ρ.round ≠ 0 → ρ.ch.task = none)
  waiting : ∀ r ∈ ρ.waiting, r.fields = ρ.ask.fields ρ.round ∧ ¬ ρ.Over
  blocks : ρ.seeds.length = ρ.ask.L.blocks ∧ ρ.mu.length = ρ.ask.L.blocks ∧ ρ.programs.length = ρ.ask.L.blocks ∧ ρ.ready.length = ρ.ask.L.blocks
  first : ρ.round = 0 → ρ.coins.st ≠ none ∧ ρ.rnds = [] ∧ ρ.e = [] ∧ ρ.leaves = [] ∧ ρ.session = none ∧
    ∃ π ∈ ρ.pairs, π.set = ρ.ask.set ∧ π.place = ρ.place
  upload : 1 ≤ ρ.round → ρ.rnds.length = 1 ∧ ρ.e.length = ρ.ask.L.coins ∧ (ρ.leaves.length = ρ.ask.L.blocks ∧ ∀ x ∈ ρ.leaves, x.length = 48 * ρ.ask.L.per) ∧
    ∃ σ ∈ ρ.session, σ.plan = ρ.ask.plan ∧ σ.pairs.set = ρ.ask.set ∧ σ.pairs.place = ρ.place ∧ σ.load = ρ.load
  heard : 2 ≤ ρ.round → ρ.pieces.length = 128 * ρ.size ∧ ρ.list.length = ρ.size * ρ.ask.entry
  toss : ρ.toss ≠ none ↔ 3 ≤ ρ.round
  chain : ρ.chain.Fits ρ.ask.L ∧ ρ.chain.round = ρ.round - ρ.ask.multiply + (if ρ.Over then 1 else 0) ∧ (ρ.chain.round = 0 → ρ.chain = .start ρ.ask.L ρ.ask.ahead)
  stage : ρ.ask.multiply ≤ ρ.round → ∀ σ ∈ ρ.session, σ.stage = if ρ.chain.round = 0 then 7 else 8
  programs : ∀ x ∈ ρ.chain.running, ∃ p ∈ ρ.programs[x.1]!, p.L = ρ.ask.L ∧ p.round = x.2
  ready : ∀ b : ℕ, ρ.ready[b]! ≠ none ↔ ρ.chain.steps[b]? = some ρ.chain.ready
  spare : 2 ≤ ρ.chain.round → ρ.spare.length = 5 * ρ.ask.L.groups
  next : ρ.ch.next = (ρ.round + 1) % 2 ^ 16
structure Reads (r : pool.Run) (ρ : Run) : Prop where
  (request : RequestIs r.request ρ.ask) (numbers : r.load.id = ρ.load ∧ r.place.val = ρ.place ∧ r.round.val = ρ.round)
  (channel : ChanIs r.channel ρ.ch) (waiting : ∀ w ∈ ρ.waiting, Awaits r.channel ρ.ch w)
  (coins : CoinsIs r.coins ρ.coins) (tosses : TossesIs ρ.ch r.tosses 1 1 ρ.rnds none) (later : strs r.later.val.val = [ρ.later.1, ρ.later.2])
  (pairs : Option.Rel PairsIs r.pairs ρ.pairs) (session : Option.Rel SessionIs r.session ρ.session)
  (chain : ChainIs r.chain ρ.chain) (programs : List.Forall₂ (Option.Rel ProgramIs) r.programs.val ρ.programs)
  (pieces : bytes r.tossed.val = ρ.tossed ∧ text r.pieces = ρ.pieces)
  (e : Holds r.listed.e.val ρ.e) (mu : r.listed.mu.val.map fourOf = ρ.mu ∧ ∀ x ∈ r.listed.mu.val, Words x.val)
  (kept : strs r.listed.seeds.val = ρ.seeds ∧ owned r.listed.leaves.val = ρ.leaves)
  (heard : text r.listed.list = ρ.list) (secret : bytes r.listed.secret.val = ρ.secret) (toss : r.toss.map (bytes ·.val) = ρ.toss)
  (ready : List.Forall₂ (Option.Rel fun x y => RecordIs x.1 ρ.ask.L y.1 ∧ bytes x.2.val = y.2) r.ready.val ρ.ready) (spare : MoulinUnaided.Wire.Holding r.spare.val ρ.spare)
  (idle : r.channel.crs_seed = none ∧ (ρ.waiting = none → r.channel.waiting = none))
  (erased : ρ.coins.st = none → r.coins.secret.val = [] ∧ r.coins.string.val = [])
def RunIs (r : pool.Run) (ρ : Run) : Prop := Reads r ρ ∧ ρ.Fine
def NextIs : pool.Next → Next → Prop
  | .Send x, .send y => text x = y | .Write x, .write y => IsWrite x y | .Ready, .ready => True | _, _ => False
/-- The store is that of the pool's load and, once a session stands, of its party. -/
def Run.On (ρ : Run) (l : Loaded) : Prop := l.load = ρ.load ∧ (ρ.session ≠ none → l.store.party = ρ.party)
/-- A step keeps request, load, place and spent groups, all that blocks read once the toss seed stands, and what a ready block reads. -/
def Run.Keeps (ρ ρ' : Run) : Prop := ρ'.ask = ρ.ask ∧ ρ'.load = ρ.load ∧ ρ'.place = ρ.place ∧
  ρ'.session.map (·.spent) = some (ρ.session.elim 0 (·.spent)) ∧ (ρ.toss ≠ none →
    (ρ'.sid, ρ'.toss, ρ'.e, ρ'.mu, ρ'.seeds, ρ'.leaves, ρ'.list) = (ρ.sid, ρ.toss, ρ.e, ρ.mu, ρ.seeds, ρ.leaves, ρ.list)) ∧
  ∀ b : ℕ, ρ.ready[b]! ≠ none → ρ'.ready[b]! = ρ.ready[b]! ∧ ρ'.spare = ρ.spare
/-- After a message a reply is due, after marks Multiply is due, and at the end all blocks are ready. -/
def Run.Then (ρ : Run) (l : Loaded) (x : Next × Run × Loaded) : Prop := ρ.Keeps x.2.1 ∧ x.2.1.On x.2.2 ∧ match x.1 with
  | .send _ => x.2.1.Due ∧ x.2.2 = l
  | .write w => x.2.1.Owes ∧ ∃ parties failed, (w, x.2.2) = l.mark parties failed
  | .ready => x.2.1.Over ∧ x.2.2 = l

/-- **The start and the small calls.** A key that serves the group belongs to its set and meets GlazeJoined.Tested. A group in another form is refused. -/
class Starts [Ext] : Prop where
  start : ∀ {g A Φ L l q a} (K : glaze_joined.keys.Key) ν (task : Slice U8) count fresh, Built g A Φ →
    ((keyWith K ν).Serves (setting g A Φ) → K.id ∈ K.set.val) → ((keyWith K ν).Serves (setting g A Φ) → Tested g.row K) → IsLoaded L l → RequestIs q a →
    pool.Run.start g K L q task count fresh ⦃ r => Alike (fun x y => RunIs x.1 y.1 ∧ text x.2 = y.2) r
      (start (setting g A Φ) (keyWith K ν) l a (bytes task.val) count.val (bytes fresh.val)) ⦄
  other : ∀ g (K : glaze_joined.keys.Key) b L q task count fresh, g.row.form ≠ glaze_joined.form.Form.PLAIN → K.serves g = .ok b →
    pool.Run.start g K L q task count fresh = .ok (.Err .Task)
  names : ∀ {r ρ}, RunIs r ρ → r.sid ⦃ x => bytes x.val = ρ.sid ⦄ ∧ r.over ⦃ x => x = true ↔ ρ.Over ⦄
  ofBlock : ∀ {r ρ} (b : Usize), RunIs r ρ → b.val < ρ.ask.L.blocks →
    r.of_block b ⦃ x => Alike (fun u v => RecordIs u.1 ρ.ask.L v.1 ∧ bytes u.2.val = v.2) x (ρ.ofBlock b.val) ⦄
  block : ∀ {r ρ} (K : glaze_joined.keys.Key) ν (b : Usize), RunIs r ρ → Small 31 (ip K.tested.kappa) → b.val < ρ.ask.L.blocks →
    r.block K b ⦃ x => GlazeSamples.Prover.blockOf x = ρ.block (keyWith K ν) b.val ⦄
  kept : ∀ {r ρ} (j b : Usize), RunIs r ρ → 2 ≤ ρ.round → j.val < ρ.size → b.val < ρ.ask.L.blocks → r.kept j b ⦃ y => bytes y.val = ρ.kept j.val b.val ⦄
  places : ∀ {r ρ L l} j b, RunIs r ρ → IsLoaded L l → r.places L j b ⦃ x => GlazeSamples.Prover.PlacesIs x (ρ.places l j.val b.val) ⦄
  node : ∀ (c : Slice U8) x, c.length < 2 ^ 32 → pool.node c x ⦃ y => bytes y.val = nodeOf (bytes c.val) (Strings.front x) ⦄
/-- **The rounds**, on all replies under 2^31 bytes. After a refusal the store is as it was, and the pool is not read again. -/
class Laws [Ext] (O : outParam Fns) : Prop where
  take : ∀ {r ρ L l} (K : glaze_joined.keys.Key) ν last (y : Slice U8), y.length < 2 ^ 31 → RunIs r ρ → ρ.Due → IsLoaded L l → ρ.On l → Small 31 (ip K.tested.kappa) →
    Runs (r.take K L last y) (O.take ρ (keyWith K ν) l (last.map (bytes ·.val)) (bytes y.val)).run fun x z =>
      Alike (fun n v => NextIs n v.1 ∧ RunIs x.2.1 v.2.1 ∧ IsLoaded x.2.2 v.2.2 ∧ ρ.Then l v) x.1 z ∧ ∀ e, z = .error e → x.2.2 = L
  multiply : ∀ {r ρ L l}, RunIs r ρ → ρ.Owes → IsLoaded L l → Runs (r.multiply L) (O.multiply ρ l).run fun x z =>
    Alike (fun m v => text m = v.1 ∧ RunIs x.2 v.2 ∧ ρ.Keeps v.2 ∧ v.2.Due) x.1 z

/-- **Requests, starts and rounds are those of the text**, on the laws of the layers below. -/
def RequestsClaim : Prop := ∀ [Ext], Words64 → ∀ [Class.Laws] [Layout.Laws] [Strings.Laws] [Plan.Laws] [GlazeSamples.Prover.Sized], Requests
def StartsClaim : Prop := ∀ [Ext], Words64 → ∀ [Requests] [Chain.Laws] [Streams.Laws] [Load.Laws], Starts
def Claim : Prop := ∀ [Ext], Words64 → ∀ R S [Requests] [Starts] [Class.Laws] [Layout.Laws] [Chain.Laws] [Plan.Laws] [Program.Laws] [Streams.Laws] [Strings.Laws] [Load.Laws] [GlazeSamples.Prover.Laws R] [Session.Base]
  [Session.Laws S], Laws (spec R S)

end Refine.GlazeLevers.Pool
