import Refine.ChainDesk.Spec.Room
import Refine.ChainBoard.Spec.Runs
/-! # What the rules of the desk ensure

Each claim speaks of the functions of Spec, in the words of section 5 of specs/simplex-prepared.md. Statement.lean says
that the translated calls compute these functions. -/
noncomputable section
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
open Common (Bytes)
open varve (setup.Setup)
open Refine.ChainBoard.Spec (Session Post Place Entry Parties Dig Fits Fields partOf maxPart rank)
open _root_.Consensus.Receipts (faults)

/-! ## Announced blocks -/

/-- A block is lacked only after the store was asked. -/
def Heard.Asked {P : Type} (h : Heard P) : Prop := ∀ x ∈ h.seen, x.2.lacks = some true → x.2.asked
/-- All announced blocks lie in the epoch e or before it. -/
def Heard.Within {P : Type} (h : Heard P) (e : ℕ) : Prop := ∀ x ∈ h.seen, x.1.height / h.length ≤ e

/-- Each call keeps Good, Asked and Within. The last block of an epoch leaves no announcement, so the next epoch begins
from none. -/
def Announcements : Prop := ∀ (P : Type) [LinearOrder P] (h : Heard P) (c : Chain P) e,
  let Kept (h : Heard P) := h.Good c.voters.length ∧ h.Asked ∧ h.Within e
  (c.height + 1) / h.length ≤ e → Kept h →
    (∀ p x size, Kept (h.have c p x size).1) ∧ (∀ x, Kept (h.voted x) ∧ Kept (h.taken x).1) ∧
    (∀ x b, Kept (h.held x b).1) ∧
    (∀ height, Kept (h.finalized height) ∧ ((e + 1) * h.length ≤ height + 1 → (h.finalized height).seen = [])) ∧
    (h.seen = [] → Kept (h.begin c).1 ∧ (h.begin c).1.early.Forall fun x => x.1 ∈ c.names)

/-- The states in one epoch of these voters, with the log of the announcements that counted. -/
inductive Heard.Reached {P : Type} [LinearOrder P] (voters : List P) : Heard P → List (P × Told) → Prop
  | first {h : Heard P} : h.Good voters.length → h.seen = [] → Reached voters h []
  | «have» {h log} {c : Chain P} {p x size} : Reached voters h log → c.voters = voters →
      Reached voters (h.have c p x size).1 (if (h.have c p x size).1.told = h.told then log else (p, x) :: log)
  | voted {h log x} : Reached voters h log → Reached voters (h.voted x) log
  | taken {h log x} : Reached voters h log → Reached voters (h.taken x).1 log
  | held {h log x b} : Reached voters h log → Reached voters (h.held x b).1 log
  | finalized {h log height} : Reached voters h log → Reached voters (h.finalized height) log

/-- **A draw only on f' + 1.** A block is lacked, and so drawn, only if more than f' voters have announced its view, height
and digest, and only its announcers are asked for it. A voter counts once for a view, so in the whole epoch at most
n / (f' + 1) blocks of one view have so many announcers. The state after begin is such a state. -/
def Lacked : Prop := ∀ (P : Type) [LinearOrder P] (voters : List P),
  (∀ h log, Heard.Reached voters h log →
    let Enough (x : Told) := faults voters.length < (voters.toFinset.filter fun p => (p, x) ∈ log).card
    (∀ x ∈ h.seen, (∀ y ∈ x.2.voters, ∃ p, place voters p = some y.1 ∧ (p, x.1) ∈ log) ∧ (x.2.lacks = some true → Enough x.1)) ∧
    (∀ p x y, (p, x) ∈ log → (p, y) ∈ log → x.view = y.view → x = y) ∧
    ∀ v (X : Finset Told), (∀ x ∈ X, x.view = v ∧ Enough x) → X.card * (faults voters.length + 1) ≤ voters.length) ∧
  ∀ (h : Heard P) (c : Chain P), c.voters = voters → h.Good voters.length → h.seen = [] →
    ∃ log, Heard.Reached voters (h.begin c).1 log

/-- A record asks the store once, when it has more than f' announcers. At no time do more than n / (f + 1) blocks of one
view have more than f announcers. -/
def Draws : Prop := ∀ (P : Type) [LinearOrder P] (h : Heard P) (c : Chain P), h.Good c.voters.length →
  (∀ p x size, (h.have c p x size).2.2 → (∀ s ∈ look h.seen x, s.asked = false) ∧
    ∃ s ∈ look (h.have c p x size).1.seen x, s.asked ∧ faults c.voters.length < s.voters.length) ∧
  ∀ v f, (h.seen.countP fun x => x.1.view = v ∧ f < x.2.voters.length) * (f + 1) ≤ c.voters.length

/-! ## Pieces -/

section
variable {P : Type} [LinearOrder P]
/-- Heads, parts and bundles have the digests that name them, under the hashes of kinds 0, 1 and 2. -/
def Named (hash : ℕ → List ℕ → Dig) (n : Name) (b : Bytes) : Prop := n.kind < 3 → n = named n.kind (hash n.kind (nums b))
def Shelf.Sound (hash : ℕ → List ℕ → Dig) (s : Shelf P) : Prop := ∀ x ∈ s.pieces, Named hash x.1 x.2.bytes
/-- The node holds the head, and a piece under the digest that it names for reader j unless that part is empty. -/
def Shelf.Has (s : Shelf P) (st : setup.Setup) (void : Dig) (p : Post) (j : ℕ) : Prop :=
  ∃ signed ∈ s.head st p, ∀ d ∈ partOf (nums signed) j, d = void ∨ s.Holds (named 1 d)
/-- The entry is true of the shelf. An own part that is named lies within the bound of its step. -/
def Shelf.Backs (s : Shelf P) (st : setup.Setup) (void : Dig) (c : Session) : Entry → Prop
  | .heads _ j H Q _ => (∀ i ∈ H, ∀ a ∈ c.posts i, (s.head st a.post).isSome) ∧
      ∀ i ∈ Q, ∀ a ∈ c.posts i, s.HasPart st void a.post j
  | .bundles _ _ B _ => ∀ i ∈ B, ∀ a ∈ c.posts i, (s.head st a.post).isSome ∧ ∀ j ∈ a.owed, s.Has st void a.post j
  | _ => True
end

/-- Each call keeps the digests, if new pieces have theirs. The parts of a bundle that passed have theirs. -/
def Digests : Prop := ∀ (P : Type) [LinearOrder P] hash (s : Shelf P), s.Sound hash →
  (∀ n b since, Named hash n b → (s.put n b since).Sound hash) ∧ (∀ n S r, (s.grant n S r).Sound hash) ∧
  (∀ e, (s.close e).Sound hash) ∧ (∀ v h d b, (s.vote v h d b).Sound hash) ∧ (∀ n b, (s.fragment n b).Sound hash) ∧
  (∀ st c h me w, (s.finalized st c h me w).Sound hash) ∧ (∀ st void c me, (s.reply st void c me).1.Sound hash) ∧
  ∀ key turn (parts : Option (List Bytes)),
    (s.unbundled key turn (parts.map (·.map fun b => (List.ofFn (hash 1 (nums b)), b)))).1.Sound hash

/-- Each held block is in the list of voted blocks. -/
def Shelf.Voted {P : Type} [LinearOrder P] (s : Shelf P) : Prop := ∀ x ∈ s.pieces, x.1.kind = 5 → ∃ y ∈ s.voted, y.1 = x.1.digest
/-- **At most 64 blocks are served,** if blocks come by votes alone. A new block is held after its vote, and a vote drops
no block but the oldest. -/
def Served : Prop := ∀ (P : Type) [LinearOrder P] B (s : Shelf P), s.Good B → s.Voted →
  (s.pieces.countP (·.1.kind = 5)) ≤ 64 ∧
  (∀ (n : Name) b since, n.kind ≠ 5 → (s.put n b since).Voted) ∧ (∀ n S r, (s.grant n S r).Voted) ∧
  (∀ e, (s.close e).Voted) ∧ (∀ v h d b, (s.vote v h d b).Voted) ∧ (∀ n b, (s.fragment n b).Voted) ∧
  (∀ st c h me w, (s.finalized st c h me w).Voted) ∧ (∀ st void c me, (s.reply st void c me).1.Voted) ∧
  (∀ key turn parts, (s.unbundled key turn parts).1.Voted) ∧
  ∀ v h d b, (¬ s.Holds (toLex (5, d)) → (∀ y ∈ s.voted, y.1 ≠ d) → (s.vote v h d b).bytes (toLex (5, d)) = some b) ∧
    ∀ n, n ≠ toLex (5, d) → (∀ y ∈ s.voted.head?, n ≠ toLex (5, y.1)) → (s.vote v h d b).bytes n = s.bytes n

/-- The next board of a session is in a later round, or in no earlier stage. While heads runs the posts stay, and while
bundles runs so do debts and shows. -/
def Next (c c' : Session) : Prop := c.round < c'.round ∨ c.round = c'.round ∧ rank c.stage ≤ rank c'.stage ∧
  (c.stage = .heads → c'.stage = .heads → ∀ i, (c'.posts i).map (·.post) = (c.posts i).map (·.post)) ∧
  (c.stage = .bundles →
    ∀ i, (c'.posts i).map (fun a => (a.post, a.owed, a.shown)) = (c.posts i).map fun a => (a.post, a.owed, a.shown))
/-- A block leads to such a board, while the counter of rounds is below its cap. -/
def Blocks : Prop := ∀ (c c' : Session) w h entries, c.block w h entries = some c' → c.round < 65535 → Next c c'

/-- The states of a member in a session: the board, the shelf and the tests that have begun, also in earlier sessions.
Pieces come with their digests, streams move, and tests end in any order and late. -/
inductive Reached {P : Type} [LinearOrder P] (hash : ℕ → List ℕ → Dig) (st : setup.Setup) (me : ℕ) :
    Session → Shelf P → List Test → Prop
  | opens {c} {s : Shelf P} {ts h w} : s.Sound hash → (∀ t ∈ ts, t.turn ≤ s.turn) → c.since = h → c.stage = .posts →
      Reached hash st me c (s.finalized st c h me w) ts
  | final {c c' s ts h w} : Reached hash st me c s ts → Next c c' → Reached hash st me c' (s.finalized st c' h me w) ts
  | close {c s ts e} : Reached hash st me c s ts → Reached hash st me c (s.close e) ts
  | put {c s ts n b since} : Reached hash st me c s ts → Named hash n b → Reached hash st me c (s.put n b since) ts
  | grant {c s ts n S r} : Reached hash st me c s ts → Reached hash st me c (s.grant n S r) ts
  | vote {c s ts v h d b} : Reached hash st me c s ts → Reached hash st me c (s.vote v h d b) ts
  | fragment {c s ts n b} : Reached hash st me c s ts → Reached hash st me c (s.fragment n b) ts
  | streams {c s ts x} : Reached hash st me c s ts → Reached hash st me c { s with streams := x } ts
  | reply {c s ts} : Reached hash st me c s ts →
      Reached hash st me c (s.reply st (hash 1 []) c me).1 (ts ++ (s.reply st (hash 1 []) c me).2.2)
  | failed {c s ts key turn} : Reached hash st me c s ts → Reached hash st me c (s.unbundled key turn none).1 ts
  | passed {c s ts t} {parts : List Bytes} : Reached hash st me c s ts → t ∈ ts → t.Passes (hash 1) (parts.map nums) →
      Reached hash st me c (s.unbundled t.key t.turn (some (parts.map fun b => (List.ofFn (hash 1 (nums b)), b)))).1 ts

/-- **Receipts are true.** In each such state pieces have their digests, and a receipt names a sender only if the node now
holds its head, and pieces under the digests that this head names for the own part or for all owed parts. This is so on
each later board of the same round and stage, where a block can take the receipt. -/
def Receipts : Prop := ∀ (P : Type) [LinearOrder P] hash st me c (s : Shelf P) ts, Reached hash st me c s ts →
  s.Sound hash ∧ (∀ t ∈ ts, t.turn ≤ s.turn) ∧ ∀ e waits, (s.reply st (hash 1 []) c me).2.1 = .receipt e waits →
    ∀ c', Relation.ReflTransGen Next c c' → c'.round = c.round → c'.stage = c.stage → s.Backs st (hash 1 []) c' e

/-- If each receipt of an honest reader in a block is true of a shelf that this reader has had, then the premise Truthful
of Refine.ChainBoard holds of all that members have held. -/
def Bridge : Prop := ∀ (P : Type) [LinearOrder P] st void E (es : ℕ → List Entry) (s : ℕ → Session) (honest : Parties)
    (had : ℕ → Shelf P → Prop),
  (∀ k < E, ∀ e ∈ es (k + 1), ∀ x ∈ e.place, x.2.2 ∈ honest → ∃ t, had x.2.2 t ∧ t.Backs st void (s k) e) →
  ChainBoard.Spec.Truthful E es s honest
    ⟨fun j p => ∃ t, had j t ∧ (t.head st p).isSome, fun j p i => ∃ t, had j t ∧ t.Has st void p i⟩

/-- A receipt without its signature. -/
def bare : Entry → Entry
  | .heads r j H Q _ => .heads r j H Q []
  | .bundles r j B _ => .bundles r j B []
  | e => e
/-- **The board's premise.** On a run of the board, let each receipt of an honest member in a block be one that the member
made by reply, at this board or an earlier one. Then Truthful holds. -/
def Honest : Prop := ∀ (P : Type) [LinearOrder P] hash st R w h₀ E es (s : ℕ → Session) (honest : Parties)
    (had : ℕ → Shelf P → Prop), ChainBoard.Spec.Run R w h₀ E es s → (∀ k ≤ E, (s k).round < 65535) → (∀ j, ∃ t, had j t) →
  (∀ k < E, ∀ e ∈ es (k + 1), ∀ x ∈ e.place, x.2.2 ∈ honest → x.2.1 = .heads ∨ x.2.1 = .bundles →
    ∃ i ≤ k, ∃ t ts e' waits, had x.2.2 t ∧ Reached hash st x.2.2 (s i) t ts ∧
      (t.reply st (hash 1 []) (s i) x.2.2).2.1 = .receipt e' waits ∧ bare e' = bare e) →
  ChainBoard.Spec.Truthful E es s honest
    ⟨fun j p => ∃ t, had j t ∧ (t.head st p).isSome, fun j p i => ∃ t, had j t ∧ t.Has st (hash 1 []) p i⟩

/-- The end of a session keeps blocks, and the tables and keys of the epoch that begins and of later ones. -/
def Closes : Prop := ∀ (P : Type) [LinearOrder P] (s : Shelf P) e, ∀ x ∈ s.pieces,
  (x ∈ (s.close e).pieces ↔ x.1.kind = 5 ∨ 3 ≤ x.1.kind ∧ e ≤ x.2.since)

/-- A receipt fits the board unless the reader's receipt is in. A show lists a held part for each reader that is owed. A
delivery lists each sender that counts, with its head, and with its part, which is empty only if it is not held and not
owed. -/
def Replies : Prop := ∀ (P : Type) [LinearOrder P] (s : Shelf P) st void,
  (∀ (c : Session) me, (∀ i, c.rules.n < i → c.posts i = none) →
    (∀ e waits, (s.reply st void c me).2.1 = .receipt e waits → me ∉ c.readers → c.Admits e) ∧
    ∀ p parts, (s.reply st void c me).2.1 = .shows p parts → ∃ a ∈ c.posts me, a.post = p ∧
      List.Forall₂ (fun j b => s.part st void p j = .ok b) (members a.owed) parts) ∧
  ∀ counted reader age held, s.deliver st void counted reader age = .due held →
    List.Forall₂ (fun x y => y.1 = x.1 ∧ s.head st x.2.post = some y.2.1 ∧
      (s.part st void x.2.post reader = .ok y.2.2 ∨
        ¬ s.HasPart st void x.2.post reader ∧ reader ∉ x.2.owed ∧ y.2.2 = [])) (placed counted) held

/-- **Who may draw.** After a final block a party may draw a piece of the session only if it could before, or the piece
is a fragment of a head that stands or counts and whose receipts do not name the party, or of a part that is owed to
it. The head of a post that counts stays, and so does the own part, whenever they came, and both are kept from the round
that closed. A piece stays until the round after the next has closed. -/
def Grants : Prop := ∀ (P : Type) [LinearOrder P] (s : Shelf P) st (c : Session) h me w, Rises s.pieces → Rises s.readers →
  let s' := s.finalized st c h me w
  let counted := (c.closed.map placed).getD []
  (∀ n, ∀ x ∈ look s'.readers n, ∀ j ∈ x.1, (∃ y ∈ look s.readers n, j ∈ y.1) ∨
    (∃ a ∈ counted ++ if 2 ≤ rank c.stage then placed c.posts else [],
      n = named 8 a.2.post.digest ∧ j ∈ c.participants ∧ j ∉ a.2.heads) ∨
    ∃ a ∈ counted, j ∈ a.2.owed ∧ ∃ b ∈ s.head st a.2.post, ∃ d ∈ partOf (nums b) j, n = named 9 d) ∧
  (∀ a ∈ counted, s'.head st a.2.post = s.head st a.2.post ∧
    (∀ x ∈ look s'.pieces (named 0 a.2.post.digest), c.round - 1 ≤ x.since) ∧
    ∀ b ∈ s.head st a.2.post, ∀ d ∈ partOf (nums b) me, s'.bytes (named 1 d) = s.bytes (named 1 d) ∧
      ∀ x ∈ look s'.pieces (named 1 d), c.round - 1 ≤ x.since) ∧
  ∀ n, ∀ x ∈ look s.pieces n, c.round - 2 ≤ x.since → ∃ y ∈ look s'.pieces n, y.bytes = x.bytes ∧ x.since ≤ y.since

/-- **Who does draw.** After a final block these parties may draw, and readers stay while their piece stays. No other call
but grant adds or takes a reader, and the end of the session leaves no reader of its pieces and no test that counts. -/
def Readers : Prop := ∀ (P : Type) [LinearOrder P] (s : Shelf P), Rises s.pieces → Rises s.readers →
  (∀ st (c : Session) h me w,
    let s' := s.finalized st c h me w
    let counted := (c.closed.map placed).getD []
    let Reads (n : Name) (j : ℕ) := ∃ x ∈ look s'.readers n, j ∈ x.1
    (∀ a ∈ counted ++ if 2 ≤ rank c.stage then placed c.posts else [], ∀ j ∈ c.participants, j ∉ a.2.heads →
      Reads (named 8 a.2.post.digest) j) ∧
    (∀ a ∈ counted, ∀ j ∈ members a.2.owed, ∀ b ∈ s.head st a.2.post, ∀ d ∈ partOf (nums b) j, Reads (named 9 d) j) ∧
    ∀ n, ∀ x ∈ look s.readers n, s'.Holds n.piece → ∀ j ∈ x.1, Reads n j) ∧
  (∀ n b since, (s.put n b since).readers = s.readers) ∧ (∀ v h d b, (s.vote v h d b).readers = s.readers) ∧
  (∀ n b, (s.fragment n b).readers = s.readers) ∧ (∀ st void c me, (s.reply st void c me).1.readers = s.readers) ∧
  (∀ key turn parts, (s.unbundled key turn parts).1.readers = s.readers) ∧
  ∀ e, (∀ x ∈ (s.close e).readers, 3 ≤ x.1.piece.kind) ∧
    ∀ key turn parts, turn ≤ s.turn → (s.close e).unbundled key turn parts = (s.close e, false)

/-! ## Requests -/

/-- From d to d' the rooms stay good and only streams change on the shelf. Each new message ends or confirms a stream
with no bytes, or is a chunk of the piece or fragment that the actor handed in, for a stream that its receiver is allowed. Each new job codes a held piece whose
fragment its peer is allowed, at the node's own place in the committee. -/
def Desk.Serves {P : Type} [LinearOrder P] (c : Chain P) (d d' : Desk P) : Prop :=
  d'.room.Good ∧ (d'.room.me = d.room.me ∧ d'.room.turn = d.room.turn) ∧ d'.shelf = { d.shelf with streams := d'.shelf.streams } ∧
  (∀ m ∈ d'.sends, m ∈ d.sends ∨ (∃ n place, m.2 = .chunk n 0 0 [] ∨ m.2 = .chunk n (2 ^ 32 - 1) place []) ∨
    ∃ n b place, d.shelf.Allowed c m.1 n ∧ d.shelf.ready n = some b ∧ place < b.length ∧
      ∃ n' ∈ [n, n.as (n.kind ||| 128)], m.2 = .chunk n' b.length place ((b.drop place).take chunk)) ∧
  ∀ j ∈ d'.jobs, j ∈ d.jobs ∨ d.shelf.Allowed c j.peer j.piece.shard ∧ d.shelf.bytes j.piece = some j.bytes ∧
    d.shelf.Uncoded j.piece ∧ j.turn = d.room.turn ∧
    ∃ x ∈ d.shelf.committee c j.piece, place x.2 d.room.me = some j.k ∧ j.n = x.2.length

/-- **Served only to those allowed.** When a session ends, its requests and jobs leave the room, and a fragment from one of
these jobs changes nothing. -/
def Requests : Prop := ∀ (P : Type) [LinearOrder P] (c : Chain P) (d : Desk P), d.room.Good →
  (∀ p (n : Name) a since now, n.kind < 256 → d.Serves c (d.want c p n a since now)) ∧
  ((∀ x ∈ d.room.parked, ∀ y ∈ x.2, y.1.kind < 256) → (∀ now, d.Serves c (d.retry c now)) ∧
    ∀ p (piece : Name) b now, piece.kind < 256 →
      Desk.Serves c { d with shelf := d.shelf.fragment piece b } (d.coded c p piece b now)) ∧
  d.room.close.Good ∧ ((∀ x ∈ d.room.close.coding, 3 ≤ x.2.kind) ∧
    ∀ x ∈ d.room.close.parked, ∀ y ∈ x.2, 3 ≤ y.1.piece.kind) ∧
  ∀ p (piece : Name) b turn now, piece.kind < 3 → turn ≤ d.room.turn →
    Desk.made { d with room := d.room.close } c p piece b turn now = { d with room := d.room.close }

/-- **Served to those allowed.** A request for chunks of a stream that is ready, from a peer that is allowed, is one call of
Streams.serve, so the claims of Refine.ChainStreams on holders apply. All peers are allowed fragments of tables, keys and
blocks. -/
def Answers : Prop := ∀ (P : Type) [LinearOrder P] (c : Chain P) (d : Desk P) p (n : Name) (a : Asked) since now b,
  n.piece.kind ≤ 5 → 0 < a.count → d.shelf.Allowed c p n → d.shelf.ready n = some b →
  let served := d.shelf.streams.serve p n b (d.shelf.streams.due p n ((d.room.waiting p n).map (·.1)) a)
  (d.want c p n a since now).sends = d.sends ++ served.2.map (p, ·) ∧ (d.want c p n a since now).shelf.streams = served.1

/-- The states of the slots, with the jobs that have not come back. -/
inductive Slots.Reached {P S : Type} [LinearOrder P] (fresh : S) : Slots P S → List (Name × ℕ) → Prop
  | first : Reached fresh {} []
  | arrive {s out x} : Reached fresh s out → Reached fresh { s with arrived := s.arrived ++ [x] } out
  | close {s out} : Reached fresh s out → Reached fresh s.close out
  | seek {s out w} : Reached fresh s out → Reached fresh (s.seek fresh w) out
  | decode {s out} {sh : Shelf P} {c} : Reached fresh s out →
      Reached fresh (s.decode sh c).1 (out ++ (s.decode sh c).2.map fun j => (j.piece, j.slot))
  | back {s a b n slot x} : Reached fresh s (a ++ (n, slot) :: b) → Reached fresh (s.back n slot x) (a ++ b)
/-- **One job for a slot.** No two jobs hold the shards of one slot, and a slot is empty just while its job is out. -/
def Alone : Prop := ∀ (P S : Type) [LinearOrder P] (fresh : S) (s : Slots P S) out, Slots.Reached fresh s out →
  Rises s.shards ∧ out.Nodup ∧ ∀ x ∈ s.shards, (x.2.2 = none ↔ (x.1, x.2.1) ∈ out)

/-- **Shard k comes from party k.** After seek, slots stand for just the pieces of wanted fragments. -/
def Fragments : Prop := ∀ (P S : Type) [LinearOrder P] (s : Slots P S), Rises s.shards →
  (∀ (sh : Shelf P) c, Rises (s.decode sh c).1.shards ∧ ((s.decode sh c).2.map (·.piece)).Nodup ∧
    ∀ j ∈ (s.decode sh c).2, (j.peer, j.piece, j.bytes) ∈ s.arrived ∧ look s.shards j.piece = some (j.slot, some j.shards) ∧
      look (s.decode sh c).1.shards j.piece = some (j.slot, none) ∧
      ∃ x ∈ sh.committee c j.piece, place x.2 j.peer = some j.k ∧ j.n = x.2.length) ∧
  (∀ n slot x, Rises (s.back n slot x).shards) ∧ ∀ fresh (w : Wanted P), Rises (s.seek fresh w).shards ∧ ∀ n, (look (s.seek fresh w).shards n).isSome ↔
    ∃ x ∈ w, (ofLex x.1).2.IsShard ∧ (ofLex x.1).2.piece = n

/-- The bytes are a head of this step and party j's signature on it, under its listed key. -/
def Signed (H : Refine.Seed.Log.Calls) (st : setup.Setup) (step j : ℕ) (signed : Bytes) : Prop :=
  ∃ rest sig, Fields (nums signed) [step :: rest, sig] ∧ Refine.Seed.Log.signedBy H st.keys j Refine.Seed.Log.context
    (Refine.Seed.Log.bytesOf (H.post (Refine.Seed.dig st.sid) j (step :: rest))) sig

/-- A signature on a root is kept only from its signer and under its listed key, and the first one stays. A test that
fails spends the peer's test, and then nothing is tested. A quorum has t kept signatures of this step, of distinct
parties, with the body of the own one. -/
def Signatures : Prop := ∀ (P : Type) [LinearOrder P] (g : Gate P), Rises g.vouches →
  (∀ H (c : Chain P) p signed now, let r := g.vouch H c p signed now
    Rises r.1.vouches ∧ (∀ k, ∀ b ∈ look g.vouches k, look r.1.vouches k = some b) ∧
    (∀ x ∈ r.1.vouches, x ∈ g.vouches ∨ ∃ y ∈ c.session, place c.names p = some (ofLex x.1).2 ∧ x.2 = signed ∧
      Vouches (ofLex x.1).1 ∧ (c.names.length ≤ 128 → Signed H y.1 (ofLex x.1).1 (ofLex x.1).2 signed)) ∧
    (g.Spent p 0 now → r = (g, false)) ∧
    ∀ y ∈ c.session, ∀ j ∈ place c.names p, ∀ step, Vouches step → look g.vouches (toLex (step, j)) = none →
      Fits y.1 ⟨step, signed.length, 0⟩ (nums signed) → r.2 ∨ r.1.Spent p 0 now) ∧
  ∀ step own t, ∀ l ∈ g.quorum step own t, t ≤ l.length ∧ (l.map (·.1)).Pairwise (· < ·) ∧
    ∀ x ∈ l, look g.vouches (toLex (step, x.1)) = some x.2.1 ∧ ∀ y, Body x.2.1 y ↔ ∃ o ∈ own, Body o y

/-- If the own signature passes its test, all kept signatures are signed, and so are those of a quorum. -/
def Kept : Prop := ∀ (P : Type) [LinearOrder P] H st (g : Gate P),
  let AllSigned (g : Gate P) := ∀ x ∈ g.vouches, Signed H st (ofLex x.1).1 (ofLex x.1).2 x.2
  Rises g.vouches → AllSigned g →
    (∀ (c : Chain P) p b now, c.names.length ≤ 128 → (∀ y ∈ c.session, y.1 = st) → AllSigned (g.vouch H c p b now).1) ∧
    (∀ step j b, Signed H st step j b → AllSigned (g.own step j b)) ∧ (∀ s p e now, AllSigned (g.judge s p e now).1) ∧
    ∀ step own t, ∀ l ∈ g.quorum step own t, ∀ x ∈ l, Signed H st step x.1 x.2.1

/-- An entry is pooled only from its signer, with its signature, for a place that is open on the board and in the pool.
A peer has one test of a root and one failed test of an entry in an interval. -/
def Entries : Prop := ∀ (P : Type) [LinearOrder P] (g : Gate P) (c : Chain P) pool p e now, g.Admits c pool p e now →
  ∀ x ∈ c.session, let r := g.judge x.2 p e now
    (x.2.Ahead e ∨ x.2.Admits e) ∧ (∀ o ∈ pool, o.place ≠ e.place) ∧
    (r.2 = .pooled → x.2.rules.Authentic e ∧ ∃ y ∈ e.place, 1 ≤ y.2.2 ∧ c.names[y.2.2 - 1]? = some p) ∧
    (r.2 ≠ .pooled → ∀ pool' e', e'.place.isSome = e.place.isSome → ¬ r.1.Admits c pool' p e' now)

/-- **These streams and no others.** For the needs that Spec lists, or any others, a stream is wanted just if some need opens it, never to the node itself, with the
lowest order and the largest bound among these needs. -/
def Gathers : Prop := ∀ (P : Type) [LinearOrder P] (me : P) (needs : List (Need P)),
  let all := needs.flatMap (·.streams me)
  Rises (gather me [] needs) ∧ (∀ x ∈ all, (ofLex x.1).1 ≠ me ∧
    ∃ y ∈ look (gather me [] needs) x.1, y.1 ≤ x.2.1 ∧ x.2.2 ≤ y.2) ∧
  ∀ y ∈ gather me [] needs, (∃ x ∈ all, x.1 = y.1 ∧ x.2.1 = y.2.1) ∧ ∃ x ∈ all, x.1 = y.1 ∧ x.2.2 = y.2.2

/-- The bounds of needs lie within B, as Streams.keep asks, if the pieces in use lie within M, and M and the fragments of
such pieces among the committees in use lie within B. -/
def Within : Prop := ∀ (P : Type) [LinearOrder P] M B (g : ℕ → ℕ → ℕ) (s : Shelf P), M ≤ B →
  let Codes (n : ℕ) := ∀ m ≤ M, g n m ≤ B
  (∀ (c : Chain P) ready read, (∀ x ∈ c.named, Codes x.2.st.n.val ∧ x.2.st.plan.count.val * 2647 ≤ M ∧
    x.2.roots.size + 4 + 6753 * x.2.st.n.val ≤ M) → ∀ x ∈ rootNeeds g s c ready read, x.most ≤ B) ∧
  (∀ (c : Chain P) (h : Heard P), h.Good c.voters.length → h.largest ≤ M → Codes c.voters.length →
    ∀ x ∈ blockNeeds g c h, x.most ≤ B) ∧
  ∀ names (st : setup.Setup) void me (c : Session) working (closed : List (ℕ × (ℕ → Option Place))) (pool : List Entry),
    Codes st.n.val → (∀ step, maxPart st step ≤ M) →
    (∀ posts ∈ c.posts :: closed.map (·.2), ∀ i, ∀ a ∈ posts i, a.post.size ≤ M ∧ ∀ y ∈ a.shown, y.1 ≤ M) →
    (∀ e ∈ pool, match e with | .post _ _ p _ => p.size ≤ M | .shows _ _ size _ _ => size ≤ M | _ => True) →
    ∀ x ∈ sessionNeeds g s names st void me c working closed pool, x.most ≤ B

def Ensured : Prop := Announcements ∧ Lacked ∧ Draws ∧ Digests ∧ Served ∧ Blocks ∧ Receipts ∧ Bridge ∧ Replies ∧ Grants ∧
  Readers ∧ Requests ∧ Answers ∧ Alone ∧ Fragments ∧ Signatures ∧ Kept ∧ Entries ∧ Gathers ∧ Within ∧
  Honest ∧ Closes

end Refine.ChainDesk.Spec
