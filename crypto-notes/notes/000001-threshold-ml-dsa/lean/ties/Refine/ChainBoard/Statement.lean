import Refine.ChainBoard.Spec.Runs
import Refine.ChainBoard.Spec.Posts
import Refine.ChainBoard.Spec.Form
import Refine.ChainBoard.Spec.Journal
import Refine.Seed.Statement.Setup
import Refine.Seed.Statement.Hash
import Rust.ChainBoard.Funs
import Rust.ChainBoardHash.Funs
import Rust.SeedSign.Funs

/-!
# The board of chain-prepared refines its specification and the model Consensus.Receipts

The specification is Spec, which writes sections 4 and 5 of specs/simplex-prepared.md as far as the board goes. The claims cover src/board.rs, form.rs,
posts.rs, journal.rs, hash.rs and the plain functions of service.rs. In
f x ⦃ r => P r ⦄ the call f x returns some r for which P r holds, so it neither panics nor overflows. A call that
changes its first argument returns the reply r.1 and the new value r.2. Entries, records and bytes take any value of
their types. Words have 64 bits (Wide). Calls into varve and varve-keys are their translated code. The claims on
the board, entries, posts and covers ask that hashes and ML-DSA return, and Real shows that the crates' own bodies do.
Keys and the first part of Service take the premises of Refine.Seed (LocksAre, Setup.CallsAre and Setup.Laws). The
crates' bodies are shown to meet them only if ML-KEM returns and under two facts on hashes with no known proof (Streams and Apart in
Refine.Seed.Witness.Bodies). Founds gives the set-up that the other claims ask for without these two.

Carried is the top claim: boards that the translated Board::step computes along a chain of blocks are a run in the
sense of Spec.Runs, so they show the model's boards, and the model's four theorems hold of them. It claims no game:
signatures and digests are ideal in the model, and its premises on honest members are premises here too. Resumes says the
same if a node steps from the stored form of these boards.

Outside the claims: the compiler, Charon, Aeneas and the models in Rust/Std, with those of the crate bytes; failure to
allocate; the three impls that hand an entry's bytes to Commonware's codec, and the frame of the stored record of two
heights and two boards; start and the service's calls step, build, holds, finalized, resume and coming, which hand heights, windows and
set-ups to the claimed calls; the actor, locks, streams and disks; the iterator each; the derived Debug,
comparisons and orders, but for those that the claimed calls use. No claim says that the posts of honest members lie
within the bounds on heads, parts and bundles.
-/

noncomputable section
namespace Refine.ChainBoard

open Aeneas Aeneas.Std Aeneas.Std.WP chain_prepared Finset Classical
open varve (setup.Setup setup.Plan setup.Identity table.Table)
open Refine.Seed (dig key SetupOk PlanOk DigestsAre Digests Locks LocksAre keyView rowOfView rowsOf pairsLen packedLen
  nodesOf leafBytes headBytes leafOf)
open Refine.Seed.Log (KeysOk SigningOk frame Short)
open Rust (nats)
open Spec

/-! ## Rust values as values of the specification -/

/-- Words have 64 bits. -/
def Wide : Prop := Usize.max = 2 ^ 64 - 1

/-- The parties of a set of 128 bits. -/
def parties (x : U128) : Parties := (Icc 1 128).filter fun j => x.val.testBit (j - 1)
def stage : board.Stage → Consensus.Receipts.Stage
  | .Posts => .posts | .Heads => .heads | .Shows => .shows | .Bundles => .bundles
def post (p : board.Post) : Post := ⟨p.step.val, p.size.val, dig p.digest⟩
def place (a : board.Place) : Place :=
  ⟨post a.post, parties a.heads, parties a.owed, a.show.map fun x => (x.1.val, dig x.2), parties a.bundles⟩
def entry : board.Entry → Entry
  | .Post r j p s => .post r.val j.val (post p) (nats s.val)
  | .Heads r j h p s => .heads r.val j.val (parties h) (parties p) (nats s.val)
  | .Show r j z d s => .shows r.val j.val z.val (dig d) (nats s.val)
  | .Bundles r j b s => .bundles r.val j.val (parties b) (nats s.val)
  | .Root r c p => .root (dig r) (nats c.val) (nats p.val)
def roots (r : board.Roots) : Roots := ⟨r.table.map dig, r.size.val, r.keys.map dig⟩
def record (r : board.Record) : Record :=
  ⟨r.view.val, r.parent.val, r.seeds.val.map key, roots r.next, r.entries.val.map entry⟩
/-- Party j stands at place j - 1 of a list. -/
def places (l : List (Option board.Place)) : ℕ → Option Place :=
  fun j => if j = 0 then none else l[j - 1]?.join.map place
def session (H : Calls) (c : board.Session) : Session where
  rules := rulesOf c.setup.val H
  round := c.round.val
  stage := stage c.stage
  since := c.since.val
  participants := parties c.participants
  steps j := if j = 0 then 0 else (nats c.steps.val).getD (j - 1) 0
  posts := places c.posts.val
  readers := parties c.readers
  named := c.named.val
  roots := roots c.roots
  closed := c.closed.map fun v => places v.val.val
def boardOf (H : Calls) (b : board.Board) : Board := ⟨roots b.running, b.session.map (session H)⟩
def journal (j : journal.Journal) : Journal := ⟨j.at.val, nats j.board.val, j.seen.val⟩
def picked : journal.Pick → Pick | .Before => .before | .After => .after | .First => .first | .Lost => .lost

/-- The set-up is in range and holds expanded keys, as Setup::new makes it (Refine.Seed.Setup.InRange). -/
def SetUp (st : setup.Setup) : Prop := SetupOk st ∧ KeysOk st.keys
/-- Each list has one place for each party. Session::open and the reader of stored boards make such lists. -/
def Formed (c : board.Session) : Prop :=
  SetUp c.setup.val ∧ c.steps.length = c.setup.val.n.val ∧ c.posts.length = c.setup.val.n.val ∧
    ∀ v ∈ c.closed, v.val.length = c.setup.val.n.val
/-- The session c' is formed, has the set-up of c, and reads as s. -/
def Becomes (H : Calls) (c c' : board.Session) (s : Session) : Prop := Formed c' ∧ c'.setup = c.setup ∧ session H c' = s

/-- These readings lose nothing, so a claim on the reading fixes the Rust value. -/
def Binding : Prop :=
  Function.Injective entry ∧ Function.Injective record ∧ Function.Injective journal ∧
  ∀ H c c', Formed c → Formed c' → c.setup = c'.setup → session H c = session H c' → c = c'

/-! ## Outside calls -/

/-- The hashes return on all inputs, and Sign and Verify on expanded keys, with the values of H. -/
def CallsAre [varve_keys.Ext] (H : Calls) : Prop :=
  Refine.Seed.Log.CallsAre H.toCalls ∧ DigestsAre H.toDigests ∧
    ∀ t k, varve_keys.hash.shown t k ⦃ d => dig d = H.shown (dig t) (dig k) ⦄

/-- Pure functions for the four hashes of this crate. -/
structure Own where
  (head bundle : Bytes → Dig)
  signing : Refine.Seed.Key → Refine.Seed.Key
  secret : Refine.Seed.Key → Refine.Seed.Session.Wide

def OwnAre [Ext] (O : Own) : Prop :=
  (∀ b, hash.head b ⦃ d => dig d = O.head (nats b.val) ⦄) ∧ (∀ b, hash.bundle b ⦃ d => dig d = O.bundle (nats b.val) ⦄) ∧
  (∀ s, hash.signing s ⦃ k => key k = O.signing (key s) ⦄) ∧
  ∀ s, hash.secret s ⦃ k => Refine.Seed.Session.wide k = O.secret (key s) ⦄

/-! ## The claims on board.rs -/

/-- Sets, bounds, and the views of a record, whose parent is a view of consensus below 2^64 - 1. -/
def Sizes : Prop := Wide →
  (∀ j : U16, 1 ≤ j.val → j.val ≤ 128 → board.only j ⦃ x => parties x = {j.val} ⦄) ∧
  (∀ st step, SetupOk st → board.max_part st step ⦃ x => x.val = maxPart st step.val ⦄ ∧
    board.max_head st step ⦃ x => x.val = maxHead st step.val ⦄) ∧
  (∀ st size, SetupOk st → board.max_stored st size ⦃ x => x.val = size.val + 4 + 6753 * st.n.val ⦄) ∧
  (∀ n : Usize, 1 ≤ n.val → n.val ≤ 2 ^ 32 →
    board.max_entry n ⦃ x => x.val = 16 + 48 + 593 + Consensus.Receipts.quorum n.val * 3310 ⦄) ∧
  (∀ r : board.Record, r.parent.val + 1 < 2 ^ 64 → board.Record.views r ⦃ v => nats v.val = (record r).views ⦄ ∧
    ∀ pl, PlanOk pl → board.Record.seeded r pl ⦃ v =>
      nats v.val = (record r).views.filter fun u => (rowOfView pl u).isSome ⦄) ∧
  (∀ r due, board.Record.shows r due ⦃ b => b = true ↔ (record r).view = (record due).view ∧
    (record r).parent = (record due).parent ∧ (record r).seeds = (record due).seeds ⦄) ∧
  board.ENTRIES.val = 1024 ∧ board.SKIPPED.val = 16

/-- Entries: the place, the size, the signed message, signing and the test of the signature. The message fixes the
name of the session and all of an entry but its signature. -/
def Entries [Ext] : Prop := Wide →
  (∀ e, board.Entry.place e ⦃ x => x.map (fun y => (y.1.val, stage y.2.1, y.2.2.val)) = (entry e).place ⦄) ∧
  (∀ e, (entry e).size < 2 ^ 64 → board.Entry.size e ⦃ x => x.val = (entry e).size ⦄) ∧
  (∀ e st, board.Entry.signed e st ⦃ x => x.map (fun y => (y.1.val, nats y.2.val)) =
    (entry e).place.map fun y => (y.2.2, message st (entry e)) ⦄) ∧
  (∀ e e' st st', (entry e).place.isSome → message st (entry e) = message st' (entry e') →
    st.sid = st'.sid ∧ (entry e).under [] = (entry e').under []) ∧
  (∀ H e st id coins, Refine.Seed.Log.CallsAre H → SigningOk id.signing →
    board.Entry.sign e st id coins ⦃ x => x.map entry = if (entry e).place.isSome then
      (H.sign id.signing context (message st (entry e)) (key coins)).map (entry e).under else none ⦄) ∧
  ∀ H e st, CallsAre H → SetUp st → board.Entry.authentic e st ⦃ b => b = true ↔ (rulesOf st H).Authentic (entry e) ⦄

/-- A session: each call on any entry, from any formed session. A refused entry changes nothing. A deadline lies below
2^64, and the entries of a pool take less than 2^63 bytes each, as does the room. -/
def Sessions [Ext] : Prop := Wide → ∀ H, CallsAre H →
  (∀ st h, SetUp st.val → board.Session.open st h ⦃ c =>
    Formed c ∧ c.setup = st ∧ session H c = Session.start (rulesOf st.val H) h.val ⦄) ∧
  ∀ c, Formed c →
    board.Session.done c ⦃ b => b = true ↔ (session H c).Done ⦄ ∧
    (∀ j, board.Session.listed c j ⦃ b => b = true ↔ (session H c).Listed j.val ⦄) ∧
    (∀ j, board.Session.post c j ⦃ a => a.map place = (session H c).posts j.val ⦄) ∧
    board.Session.bound c ⦃ x => parties x = (session H c).bound ⦄ ∧
    (∀ e, board.Session.admits c e ⦃ b => b = true ↔ (session H c).Admits (entry e) ⦄) ∧
    (∀ e, board.Session.awaits c e ⦃ b =>
      b = true ↔ (session H c).Ahead (entry e) ∨ (session H c).Admits (entry e) ⦄) ∧
    (∀ h e, board.Session.apply c h e ⦃ r => match (session H c).apply h.val (entry e) with
      | some s => r.1 = true ∧ Becomes H c r.2 s
      | none => r = (false, c) ⦄) ∧
    (∀ w h : U64, c.since.val + w.val < 2 ^ 64 →
      board.Session.advance c w h ⦃ c' => Becomes H c c' ((session H c).advance w.val h.val) ⦄) ∧
    ∀ h (pool : Slice board.Entry) (room : Usize), room.val < 2 ^ 63 → (∀ e ∈ pool.val, (entry e).size < 2 ^ 63) →
      board.Session.fill c h pool room ⦃ v =>
        v.val.map entry = (session H c).fill h.val (pool.val.map entry) room.val ⦄

/-- The test of a block, on any record. The session of the result has the set-up that opens, or else the running one. -/
def Boards [Ext] : Prop := Wide → ∀ H, CallsAre H → ∀ b : board.Board, (∀ c ∈ b.session, Formed c) →
  board.Board.next b ⦃ r => roots r = (boardOf H b).next ⦄ ∧
  ∀ (w h : U64) last opens r, (∀ st ∈ opens, SetUp st.val) → h.val + w.val < 2 ^ 64 →
    (∀ c ∈ b.session, c.since.val + w.val < 2 ^ 64) → board.Board.step b w h last opens r ⦃ o =>
      o.map (boardOf H) = (boardOf H b).step w.val h.val last (opens.map fun st => rulesOf st.val H) (record r) ∧
      ∀ b' ∈ o, ∀ c' ∈ b'.session, Formed c' ∧ some c'.setup = opens.or (b.session.map (·.setup)) ⦄

/-- **The code's boards are a run,** so the claims of OnRuns hold of them. Let the block of height h₀ open a session, and let E more blocks
pass the translated test, none of them the last of the epoch or one that opens a session, with the counter of rounds
below its cap. Then each of these boards holds a session, and they are a run. A stored board lacks the counted posts,
which the next step does not read (Rooms). -/
def Carried [Ext] : Prop := Wide → ∀ H, CallsAre H →
  ∀ (w : U64) (h₀ E : ℕ) (height : ℕ → U64) (before : board.Board) st (r : ℕ → board.Record) (b : ℕ → board.Board),
    (∀ c ∈ before.session, Formed c ∧ c.since.val ≤ h₀) → SetUp st.val → h₀ + E + w.val < 2 ^ 64 →
    (∀ k ≤ E, (height k).val = h₀ + k) →
    board.Board.step before w (height 0) false (some st) (r 0) = .ok (some (b 0)) →
    (∀ k < E, board.Board.step (b k) w (height (k + 1)) false none (r (k + 1)) = .ok (some (b (k + 1)))) →
    (∀ c ∈ (b E).session, c.round.val < 65535) →
    ∃ c : ℕ → board.Session, (∀ k ≤ E, (b k).session = some (c k) ∧ Formed (c k) ∧ (c k).setup = st) ∧
      Run (rulesOf st.val H) w.val h₀ E (fun k => (record (r k)).entries) fun k => session H (c k)

/-! ## The claims on form.rs -/

/-- Each writer gives the bytes of the specification, and each reader takes, from any bytes, exactly the values within
the caps whose bytes stand there: a whole entry, a record at the head of a payload, and a stored board, whose session is
read under a set-up and has no counted posts. -/
def Forms : Prop := Wide →
  (∀ e : Entry, e.bytes.length = e.size) ∧
  (∀ e, (entry e).size < 2 ^ 64 → form.Entry.to_bytes e ⦃ v => nats v.val = (entry e).bytes ⦄) ∧
  (∀ b, form.Entry.from_bytes b ⦃ r => ∀ e, r = some e ↔ (entry e).Capped ∧ nats b.val = (entry e).bytes ⦄) ∧
  (∀ r, (record r).bytes.length < 2 ^ 64 → form.Record.to_bytes r ⦃ v => nats v.val = (record r).bytes ⦄) ∧
  (∀ b, service.record b ⦃ o => ∀ r, o = some r ↔ (record r).Capped ∧ (record r).bytes <+: nats b.val ⦄) ∧
  ∀ H, (∀ x : board.Board, (∀ c ∈ x.session, Formed c) →
      form.Board.to_bytes x ⦃ v => nats v.val = (boardOf H x).bytes ⦄) ∧
    ∀ b setup, (∀ st ∈ setup, SetUp st.val) → form.Board.from_bytes b setup ⦃ o => ∀ x, o = some x ↔
      match x.session with
      | some c => setup = some c.setup ∧ Formed c ∧ c.closed = none ∧ nats b.val = (boardOf H x).bytes
      | none => ∃ rest, nats b.val = (roots x.running).bytes ++ rest ∧ (setup = none ∨ rest = []) ⦄

/-- An entry within the caps that counts lies within max_entry, and a record whose entries a leader took from a pool
within the caps fits the room that max_record gives. The bytes of a board change when a session opens, as Kept asks,
and a last block that does not change them leaves the blank board. Neither the bytes nor the next step depend on the
counted posts. -/
def Rooms : Prop :=
  (∀ H st (s : Session) h e, SetupOk st → s.rules = rulesOf st H → e.Capped → (s.apply h e).isSome →
    e.size ≤ 16 + 48 + 593 + Consensus.Receipts.quorum st.n.val * 3310) ∧
  (∀ H st (s : Session) h pool room members (r : Record), SetupOk st → s.rules = rulesOf st H → st.n.val ≤ members →
    (∀ e ∈ pool, e.Capped) → r.seeds.length ≤ 17 → r.entries = s.fill h pool room →
    r.bytes.length ≤ 1024 + max room (16 + 48 + 593 + Consensus.Receipts.quorum members * 3310)) ∧
  (∀ b b' : Board, b.session = none → b'.session.isSome → b'.bytes ≠ b.bytes) ∧
  (∀ (b : Board) w h opens r, ∀ b' ∈ b.step w h true opens r, b'.bytes = b.bytes → b.bytes = Board.bytes ⟨{}, none⟩) ∧
  ∀ b : Board, let stored : Board := ⟨b.running, b.session.map fun s => { s with closed := none }⟩
    stored.bytes = b.bytes ∧ stored.step = b.step

/-- The board without its counted posts. -/
def stored (b : board.Board) : board.Board := ⟨b.running, b.session.map fun c => { c with closed := none }⟩
/-- **Across a restart.** A board that is written and read back under the set-up of its session, if it has one, comes back
without its counted posts, and takes the same next step. So Carried also holds if a node steps from the stored form a k
of the board b k. That the service finds the right set-up is outside. -/
def Resumes [Ext] : Prop := Wide → ∀ H, CallsAre H →
  (∀ (b : board.Board) setup, (∀ c ∈ b.session, Formed c ∧ setup = some c.setup) → (∀ st ∈ setup, SetUp st.val) →
    form.Board.to_bytes b ⦃ v => form.Board.from_bytes v.slice setup = .ok (some (stored b)) ⦄ ∧
    ∀ (w h : U64) last opens r, (∀ st ∈ opens, SetUp st.val) → h.val + w.val < 2 ^ 64 →
      (∀ c ∈ b.session, c.since.val + w.val < 2 ^ 64) →
      board.Board.step (stored b) w h last opens r = board.Board.step b w h last opens r) ∧
  ∀ (w : U64) (h₀ E : ℕ) (height : ℕ → U64) (before : board.Board) st (r : ℕ → board.Record) (a b : ℕ → board.Board),
    (∀ c ∈ before.session, Formed c ∧ c.since.val ≤ h₀) → SetUp st.val → h₀ + E + w.val < 2 ^ 64 →
    (∀ k ≤ E, (height k).val = h₀ + k) →
    board.Board.step before w (height 0) false (some st) (r 0) = .ok (some (b 0)) →
    (∀ k < E, a k = b k ∨
      ∃ v, form.Board.to_bytes (b k) = .ok v ∧ form.Board.from_bytes v.slice (some st) = .ok (some (a k))) →
    (∀ k < E, board.Board.step (a k) w (height (k + 1)) false none (r (k + 1)) = .ok (some (b (k + 1)))) →
    (∀ c ∈ (b E).session, c.round.val < 65535) →
    ∃ c : ℕ → board.Session, (∀ k ≤ E, (b k).session = some (c k) ∧ Formed (c k) ∧ (c k).setup = st) ∧
      Run (rulesOf st.val H) w.val h₀ E (fun k => (record (r k)).entries) fun k => session H (c k)

/-! ## The claims on posts.rs -/

/-- Replies, heads and bundles, on any bytes. -/
def Posts [Ext] : Prop := Wide →
  (∀ b s s' p p', Splits b s p → Splits b s' p' → s = s' ∧ p = p') ∧
  (∀ b, posts.split b ⦃ r => (∀ x ∈ r, Splits (nats b.val) (nats x.1.val) (x.2.val.map fun y => nats y.val)) ∧
    (r = none → ∀ s p, ¬ Splits (nats b.val) s p) ⦄) ∧
  (∀ st p b, SetupOk st → posts.fits st p b ⦃ y => y = true ↔ Fits st (post p) (nats b.val) ⦄) ∧
  (∀ b (j : U16), 1 ≤ j.val → posts.part b j ⦃ d => d.map dig = partOf (nats b.val) j.val ⦄) ∧
  (∀ b, posts.body b ⦃ r => ∀ y, r.map (fun x => nats x.val) = some y ↔
    ∃ step count rest, Begins (nats b.val) (step :: count :: y) rest ⦄) ∧
  (∀ parts : Slice (Slice U8), (parts.val.map fun p => p.length + 4).sum < 2 ^ 64 →
    posts.bundle parts ⦃ v => nats v.val = parts.val.flatMap fun p => frame (nats p.val) ⦄) ∧
  (∀ H, Refine.Seed.Log.CallsAre H → ∀ b signed readers most, posts.unbundle b signed readers most ⦃ r =>
    ∀ l, r.map (fun v => v.val.map fun x => (dig x.1, nats x.2.val)) = some l ↔
      ∃ parts, Bundles H.part (nats b.val) (nats signed.val) (parties readers) most.val parts ∧
        l = parts.map fun p => (H.part p, p) ⦄) ∧
  (∀ joins table : Slice U8, 4 + joins.length + table.length < 2 ^ 64 →
    posts.store joins table ⦃ v => nats v.val = frame (nats joins.val) ++ nats table.val ⦄) ∧
  (∀ b, posts.unstore b ⦃ r => ∀ x y, r.map (fun z => (nats z.1.val, nats z.2.val)) = some (x, y) ↔
    Begins (nats b.val) x y ⦄) ∧
  ∀ O, OwnAre O → (∀ b, posts.digest b ⦃ d => dig d = O.head (nats b.val) ⦄) ∧
    ∀ b, posts.bundle_digest b ⦃ d => dig d = O.bundle (nats b.val) ⦄

/-- Covers. The size comes from any cover as the specification says, and the cover of a whole table passes under the
table's root and gives the length of its bytes. -/
def Covers [Ext] : Prop := Wide → ∀ D st, DigestsAre D → SetupOk st →
  (∀ root c, posts.table_size st root c ⦃ r => r.map (·.val) = tableSize st D (dig root) (nats c.val) ⦄) ∧
  ∀ t, Refine.Seed.Setup.TableOk D st t → posts.cover st t ⦃ c =>
    nats c.val = headBytes t.head ++ Refine.Seed.Log.bytesOf
      ((nodesOf D.node (t.rows.val.map (leafOf D (dig t.head.run)))).getD 1 0) ∧
    tableSize st D (Refine.Seed.Setup.rootOf D t) (nats c.val) = some (Refine.Seed.Setup.tableBytes t).length ⦄

/-- The keys of a session and run: one for each keyed view or none, each with this session and run, a key that passes
ML-KEM's check and a reduced offset, under the tree that Keys::new builds. That a batch ends with such keys is not
derived here. -/
def KeysMade (L : Locks) (D : Digests) (st : setup.Setup) (ks : varve_keys.key.Keys) : Prop :=
  ks.sid = st.sid ∧ ks.keys.length = st.plan.count.val ∧
  (∀ rank, ∀ k ∈ ks.keys.val[rank]?.join, k.sid = st.sid ∧ k.run = ks.run ∧
    k.view.val = st.plan.first.val + rank * st.plan.every.val ∧ k.ek.length = 1568 ∧ L.kemValid (nats k.ek.val) ∧
    k.offset.length = 205 ∧ ∀ y ∈ k.offset.val, y.val < 3329) ∧
  ks.tree.val.map dig = nodesOf D.node ((List.range ks.keys.length).map fun rank =>
    L.keyLeaf (dig ks.run) (st.plan.first.val + rank * st.plan.every.val) (leafBytes (ks.keys.val.getD rank none)))

/-- The keys of the timelock as bytes. Any bytes read as the specification says, and the bytes of such keys lie
within the bound and read back under their root. -/
def Keys [Ext] : Prop := Wide → ∀ L D st, LocksAre L → DigestsAre D → SetupOk st →
  posts.max_keys st ⦃ x => x.val = st.plan.count.val * 2647 ⦄ ∧
  (∀ root run b, posts.decode_keys st root run b ⦃ r => r.map (fun v => v.val.map (·.map keyView)) =
    keysFrom L D st (dig root) (dig run) st.plan.count.val 0 b.val ⦄) ∧
  ∀ ks, KeysMade L D st ks → posts.encode_keys ks ⦃ v => nats v.val = keysBytes ks ∧
    v.length ≤ st.plan.count.val * 2647 ∧
    keysFrom L D st (L.keysRoot (dig st.sid) (dig ks.run) ((ks.tree.val.map dig).getD 1 0)) (dig ks.run)
      st.plan.count.val 0 v.val = some (ks.keys.val.map (·.map keyView)) ⦄

/-! ## The claims on journal.rs and service.rs -/

def Journals : Prop :=
  (∀ h b s, journal.Journal.new h b s ⦃ j => journal j = ⟨h.val, nats b.val, s.val⟩ ⦄) ∧
  (∀ j h b, journal.Journal.finalized j h b ⦃ r =>
    (r.1.map fun y => (nats y.1.val, nats y.2.val), journal r.2) = (journal j).finalized h.val (nats b.val) ⦄) ∧
  (∀ j h, journal.Journal.joins j h ⦃ b => b = true ↔ (journal j).seen < h.val ⦄) ∧
  (∀ j, journal.Journal.mark j ⦃ m => m.val = (journal j).mark ⦄) ∧
  ∀ (h : Option U64) (tip start : U64), tip.val + 1 < 2 ^ 64 →
    journal.pick h tip start ⦃ p => picked p = pick (h.map (·.val)) tip.val start.val ⦄

/-- The bound on a table with its join list, which start holds below 2^31. -/
def largest (pl : setup.Plan) (n : ℕ) : ℕ :=
  let f := (n - 1) / 3
  packedLen (21 * n * rowsOf pl + pairsLen pl * f * (2 * f + 1)) + rowsOf pl + 1568 * (f * (2 * f + 1) + 5 * n)

/-- Keys for sessions, listings, the set-up under its name (16 bytes of the domain, the epoch and the attempt 0), the
height that opens a session, and two bounds. The call identity panics if key generation gives up, so the claim asks
that it gives a key of 1,952 bytes. The quiet heights leave two heights of the epoch, as start asserts. Each size
that a cover can give lies, with the room for the join list, within the bound that start tests, so it fits the 32 bits
of the board. -/
def Service [Ext] : Prop := Wide →
  (∀ (H : Refine.Seed.Setup.Calls) O, Refine.Seed.Setup.CallsAre H → Refine.Seed.Setup.Laws H → OwnAre O →
    (∀ seed, ∀ y ∈ H.lastingPair (O.signing (key seed)), y.2.length = 1952 → service.identity seed ⦃ x =>
      x.1.signing = y.1 ∧ Refine.Seed.Session.wide x.1.secret = O.secret (key seed) ∧
      key x.1.own = H.own (O.secret (key seed)) ∧ nats x.2.val = y.2 ++ H.kemKey (H.kemSeed (O.secret (key seed))) ⦄) ∧
    (∀ b, service.listing_valid b ⦃ y => y = true ↔ b.length = 3520 ∧ H.kemValid ((nats b.val).drop 1952) ∧
      (H.lastingKey ((nats b.val).take 1952)).isSome ⦄) ∧
    ∀ pl (domain : Array U8 48#usize) (epoch : U64) (ls : Slice (Slice U8)),
      let keys := ls.val.map fun l => ((nats l.val).take 1952, (nats l.val).drop 1952)
      let caller : Refine.Seed.Key := fun i => .ofNat 256 (((nats domain.val).take 16 ++ be 8 epoch.val).getD i.val 0)
      service.setup pl domain epoch ls ⦃ r =>
        (r.isSome ↔ (∀ l ∈ ls.val, 1952 ≤ l.length) ∧ Refine.Seed.Setup.Admitted H pl keys) ∧
        ∀ st ∈ r, Refine.Seed.Setup.Made H caller pl keys st ∧ SetUp st ⦄) ∧
  (∀ (p : chain_epochs.rules.Params) (h : U64), p.quiet.val + 2 ≤ p.length.val → p.length.val ≤ 2 ^ 63 →
    h.val + 1 < 2 ^ 64 → service.opens p h ⦃ b => b = true ↔
      0 < p.max_items.val ∧ 0 < p.quiet.val ∧ h.val % p.length.val + p.quiet.val + 1 = p.length.val ⦄) ∧
  (∀ n room : Usize, 1 ≤ n.val → n.val ≤ 2 ^ 32 → room.val < 2 ^ 63 → service.max_record n room ⦃ x =>
    x.val = 1024 + max room.val (16 + 48 + 593 + Consensus.Receipts.quorum n.val * 3310) ⦄) ∧
  (∀ pl (n : Usize), PlanOk pl → 1 ≤ n.val → n.val ≤ 128 → service.largest pl n ⦃ x => x.val = largest pl n.val ⦄) ∧
  ∀ D st root cover n, SetupOk st → st.n.val ≤ n → ∀ size ∈ tableSize st D root cover,
    size + 4 + 6753 * st.n.val ≤ largest st.plan n

/-- The ring holds the parties 1 to n in turn. -/
def Ring (st : setup.Setup) : Prop := nats st.keys.parties.val = List.range' 1 st.n.val

/-- If the hash of the name, ML-KEM's input check and the expansion of keys return, a set-up of the service is in range,
has this ring, and holds at each place the expansion of the key with which that listing begins. -/
def Founds [Ext] : Prop := (∀ x y, varve.hash.sid x y ⦃ _ => True ⦄) →
  (∀ k, varve.ext.kem_key_valid k ⦃ y => y = true → k.length = 1568 ⦄) →
  (∀ b, varve.ext.lasting_key b ⦃ r => ∀ k ∈ r, b.length = 1952 ∧ Refine.Seed.Log.PublicOk k ⦄) →
  ∀ pl domain epoch (ls : Slice (Slice U8)), service.setup pl domain epoch ls ⦃ r => ∀ st ∈ r, SetUp st ∧ Ring st ∧
    List.Forall₂ (fun (l : Slice U8) k => ∃ pk : Slice U8, pk.val = l.val.take 1952 ∧
      varve.ext.lasting_key pk = .ok (some k)) ls.val st.keys.keys.val ⦄

/-- A proof that passes holds signatures of more than f honest parties on the root. With Rooted, this holds for each
root that the board names. -/
def Signers : Prop := ∀ (H : Calls) st step root proof honest, SetupOk st → Ring st → Few (rulesOf st H) honest →
  Proves st H.toCalls step root proof → ∃ S ⊆ honest, st.f.val < #S ∧ ∀ j ∈ S, ∃ sig, sig <:+: proof ∧
    Refine.Seed.Log.signedBy H.toCalls st.keys j Refine.Seed.Log.context
      (Refine.Seed.Log.bytesOf (Refine.Seed.Log.idOf H.toCalls (dig st.sid) j step (Refine.Seed.Log.bytesOf root) [])) sig

/-- **The refinement.** -/
def Claim : Prop := Binding ∧ Sizes ∧ Forms ∧ Rooms ∧ Journals ∧
  ∀ [Ext], Entries ∧ Sessions ∧ Boards ∧ Carried ∧ Posts ∧ Covers ∧ Keys ∧ Service ∧ Founds

/-- **What holds of each run,** of a leader's entries, and of the journal. -/
def OnRuns : Prop :=
  Simulates ∧ Holders ∧ Counts ∧ Supplied ∧ Windows ∧ TableWindows ∧ Rooted ∧ Signers ∧ Rounds ∧ Builds ∧ Kept

/-! ## The crates' own hashes and ML-DSA -/

/-- The translated bodies of the hashes of the three crates and of the calls into ML-DSA, with ML-KEM from kem. -/
abbrev running (kem : varve_keys.Ext) : Ext where
  toVarveKeys := Refine.Seed.Hash.withBodies { kem with
    ext_lasting_pair := varve_sign.ext.lasting_pair, ext_phase_pair := varve_sign.ext.phase_pair
    ext_lasting_key := varve_sign.ext.lasting_key, ext_phase_key := varve_sign.ext.phase_key
    ext_sign := varve_sign.ext.sign, ext_verify := varve_sign.ext.verify }
  hash_head := @chain_prepared_hash.hash.head
  hash_bundle := @chain_prepared_hash.hash.bundle
  hash_signing := @chain_prepared_hash.hash.signing
  hash_secret := @chain_prepared_hash.hash.secret

/-- A label of this crate, and cSHAKE256 under it. -/
def label (s : String) : Common.Bytes := ("simplex-prepared/" ++ s).toList.map fun c => .ofNat 256 c.toNat
def labelled (s : String) (x : Common.Bytes) : ℕ → Fin 256 := Fips204.Keccak.cshake256 (label s) x

/-- The test of signatures is Verify of FIPS 204 under each expanded key, at the bounds on loops of the crate mldsa. -/
def Stock (H : Calls) : Prop := ∀ k pk, Refine.Mldsa.IsPublic k pk → ∀ c m s : Slice U8,
  (H.verify k (nats c.val) (nats m.val) (nats s.val) = true ↔ Fips204.verify (Refine.Mldsa.par k.set) Fips204.real
    Refine.Mldsa.used pk (Rust.bytes m.val) (Rust.bytes s.val) (Rust.bytes c.val) = some (some true))

/-- An entry that a party signs under a generated key passes the test of a set-up that lists this key for it, and lies
within the caps. -/
def Passes [Ext] : Prop := Wide → ∀ seed sk pk k st (id : setup.Identity) e coins e', SetUp st →
  varve.ext.lasting_pair seed = .ok (some (sk, pk)) → varve.ext.lasting_key pk.slice = .ok (some k) →
  id.signing = sk → (∀ x ∈ (entry e).place, ((nats st.keys.parties.val).idxOf? x.2.2).bind (st.keys.keys.val[·]?) = some k) →
  board.Entry.sign e st id coins = .ok (some e') → board.Entry.authentic e' st = .ok true ∧ (entry e').Capped

/-- **The real primitives.** With any ML-KEM, these bodies meet the premises of the claims on the board, with FIPS 204's
Verify on keys of ML-DSA-65, and signed entries pass. The four hashes of this crate are cSHAKE256 under labels whose first blocks differ from
each other and from those of varve and varve-keys. -/
def Real : Prop :=
  (∀ kem, (∃ H, @CallsAre (running kem).toVarveKeys H ∧ Stock H) ∧ (∃ O, @OwnAre (running kem) O) ∧
    @Passes (running kem) ∧ (∀ x y, @varve.hash.sid (running kem).toVarveKeys.toExt x y ⦃ _ => True ⦄) ∧
    ∀ b, @varve.ext.lasting_key (running kem).toVarveKeys.toExt b ⦃ r =>
      ∀ k ∈ r, b.length = 1952 ∧ k.set = .MlDsa65 ∧ Refine.Mldsa.IsPublic k (Rust.bytes b.val) ⦄) ∧
  ((Refine.Seed.Hash.labels ++ ["head", "bundle", "signing", "secret"].map label).map (Refine.Mldsa.cshakeHead [])).Nodup ∧
  (∀ b, Refine.Seed.Hash.GivesBytes (chain_prepared_hash.hash.head b) (labelled "head" (Rust.bytes b.val))) ∧
  (∀ b, Refine.Seed.Hash.GivesBytes (chain_prepared_hash.hash.bundle b) (labelled "bundle" (Rust.bytes b.val))) ∧
  (∀ s, Refine.Seed.Hash.GivesBytes (chain_prepared_hash.hash.signing s) (labelled "signing" (Rust.bytes s.val))) ∧
  ∀ s, Refine.Seed.Hash.GivesBytes (chain_prepared_hash.hash.secret s) (labelled "secret" (Rust.bytes s.val))

end Refine.ChainBoard
