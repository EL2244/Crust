import Refine.ChainLocked.Statement.Claims
import Refine.Nilas.Statement.Bodies
/-! # What the rules give

Claims on the specification, which the claims on the code carry to it call by call. No game is played here, and no chance is
bounded. -/
noncomputable section
namespace Refine.ChainLocked
open Common Rust Spec Classical
open _root_.Consensus (Suite Committee Header Proposal Subject Digest quorum faults epochOf IsLast digest)
open Refine.Chain (toCommittee toHeader Formed)
open Refine.Freshet (Lock)
open Refine.Freshet.Spec (Oracles Setting Holding Table readClaim readTable readCard checkClaim checkCard)
open Refine.RangeKeys.Spec (cut zeros)
open Refine.Maps
variable (S : Suite) (O : Oracles) (R : Relay)

/-- **Readers undo writers**, for short votes, votes, pieces and files. A restored vote is at most 5,754 bytes longer than what
came. Certificates, stored boards and the relay's cut have readers outside the translation, and no such claim. -/
def RoundTrips : Prop :=
  (∀ m, restore (shorten m) = some m) ∧ (∀ x, ∀ y ∈ restore x, y.length ≤ x.length + 5754) ∧
  (∀ k < 256, ∀ c, form (vote k c) = k ∧ content (vote k c) c.length = some c) ∧
  (∀ (h : Head) (body : Bytes) a, h.term.length = 8 → h.epoch < 2 ^ 64 → h.attempt < 256 → h.kind < 256 → h.about < 256 →
    body.length < 2 ^ 32 → 32768 ∣ a → a < body.length ∨ a = 0 →
    readPiece (h.piece body a) = some ⟨h, body.length, a, cut body a 32768⟩) ∧
  ∀ (D : Bytes → Bytes) n e tab table holding T, (∀ x, (D x).length = 48) → (⟨n⟩ : Setting).Ok → e < 2 ^ 64 → table.length < 2 ^ 32 →
    readTable O ⟨n⟩ table = .ok T → loadFile O D n (fileName e tab) (file D table holding) = some (e, T, holding)

/-! ## Chains of blocks -/

/-- A block with the committee of its term. -/
structure Block where (seats : Committee) (header : Header) (payload : Bytes)
/-- The board after a chain of blocks, newest first, that stands on a turn or on genesis. -/
def along (L : ℕ) : List Block → Option (Board × Bool)
  | [] => some (.empty, false)
  | x :: l => (along L l).bind fun b => b.1.after S O L x.seats x.header x.payload
def Rising (l : List Block) : Prop := l.IsChain fun x y => x.header.height.val = y.header.height.val + 1
/-- **Which blocks are locked.** A block that passes is locked exactly if it is not a last block, no block of its epoch up to it
retires, and a block of the epoch before recorded a card with no turn at the end of that epoch. The running card is then that
card, which T members of its term vouched for this epoch. An epoch holds one card and one retirement at most, and its last
block holds neither. -/
def LockedBlocks : Prop := ∀ L x l b locked, 2 ≤ L → Rising (x :: l) → along S O L (x :: l) = some (b, locked) →
  let epoch (y : Block) := epochOf L y.header.height
  let Cards (y : Block) := epoch y + 1 = epoch x ∧ y.payload.head? = some 1 ∧
    ∀ z ∈ l, epoch z = epoch y → IsLast L z.header.height → ¬ z.header.IsTurn
  (locked = true ↔ ¬ IsLast L x.header.height ∧ (∀ z ∈ x :: l, epoch z = epoch x → z.payload.head? ≠ some 2) ∧ ∃ y ∈ l, Cards y) ∧
  (locked = true → ∀ y ∈ l, Cards y → ∃ r ∈ vouched S O y.seats y.header.domain (epoch x) (quorum y.seats.length) y.payload.tail,
    b.running = y.payload.tail.take r.1) ∧
  ∀ y ∈ x :: l, y.payload.head? ≠ some 0 → ¬ IsLast L y.header.height ∧
    ∀ z ∈ x :: l, epoch z = epoch y → z.payload.head? = y.payload.head? → z.header.height = y.header.height
open Aeneas Aeneas.Std chain_locked in
/-- The same walk by the translated calls. -/
def walk [Ext] (L : U64) : List (chain_core.committee.Committee × chain_core.header.Header × Slice U8) →
    Result (Option (record.Board × Bool))
  | [] => do let b ← record.Board.empty; .ok (some (b, false))
  | x :: l => do
    let r ← walk L l
    match r with
    | some b => b.1.after L x.1 x.2.1 x.2.2
    | none => .ok none
open Aeneas Aeneas.Std chain_locked in
/-- **The code walks so**, on all blocks. -/
def Walks : Prop := ∀ [X : Ext], Runs X S O R → ∀ (L : U64) l, 2 ≤ L.val → (∀ x ∈ l, Formed x.1.members.val ∧ Small x.2.2.val) →
  walk L l ⦃ r => r.map (fun y => (boardOf y.1, y.2)) =
    along S O L.val (l.map fun x => ⟨toCommittee x.1, toHeader x.2.1, bytesOf x.2.2⟩) ⦄
/-- Service::step on a block, as it calls tested, board, after and note. It lies outside the translation. -/
def Records.step (L : ℕ) (r : Records) (x : Block) : Records :=
  let dg := (digest S x.header).1
  if (r.blocks dg).isSome then r else
  ((r.blocks x.header.parent.1).bind fun a => a.board.after S O L x.seats x.header x.payload).elim r fun b =>
    r.note dg ⟨x.header.height, b.1, b.2⟩
/-- Each tested block heads a rising chain of named parents down to the base, made of blocks on which the node stepped. It has
the height and the board of that chain, and is noted as locked only if the chain locks it. -/
def Rooted (L : ℕ) (base : List Block) (seen : Set Block) (r : Records) : Prop := ∀ z, ∀ a ∈ r.blocks z, ∃ x l k, base <:+ x :: l ∧
  (∀ y ∈ x :: l, y ∈ base ∨ y ∈ seen) ∧ (digest S x.header).1 = z ∧ a.height = x.header.height ∧ Rising (x :: l) ∧
  (x :: l).IsChain (fun y z => y.header.parent = digest S z.header) ∧ along S O L (x :: l) = some (a.board, k) ∧
  (a.locked = true → k = true)
/-- **The node's notes are those of chains.** A node that starts and goes on from the head of a chain with its board is rooted
there, and steps, final blocks and calls to retire keep it so. A block stands one above its parent, which the chain's own rules
test before this step. -/
def Noted : Prop := ∀ L x l b k, Rising (x :: l) → (x :: l).IsChain (fun y z => y.header.parent = digest S z.header) →
  along S O L (x :: l) = some (b, k) →
  (∀ stored e a K, Rooted S O L (x :: l) ∅ ((Records.new stored).resume (digest S x.header).1 x.header.height e (a, b) K)) ∧
  ∀ seen r, Rooted S O L (x :: l) seen r →
    (∀ y : Block, (∀ a ∈ r.blocks y.header.parent.1, y.header.height.val = a.height + 1) →
      Rooted S O L (x :: l) (insert y seen) (Records.step S O L r y)) ∧
    (∀ h z K c, Rooted S O L (x :: l) seen (r.finalized L h z K c).2) ∧ ∀ e, Rooted S O L (x :: l) seen (r.stalled e).2
/-- One of these blocks carries the card for epoch e, with the vouches of T members of the committee that came with it. -/
def Recorded (blocks : Set Block) (e : ℕ) (card : Bytes) : Prop := ∃ y ∈ blocks, y.payload.head? = some 1 ∧
  ∃ r ∈ vouched S O y.seats y.header.domain e (quorum y.seats.length) y.payload.tail, card = y.payload.tail.take r.1
/-- Each card that the node keeps for a session, or that a board holds, was recorded. -/
def Shown (blocks : Set Block) (r : Records) : Prop := ∀ e, ∀ card ∈ r.cards e, Recorded S O blocks e card
def Backed (blocks : Set Block) (b : Board) : Prop := ∀ x ∈ [b.running, b.next], x = [] ∨ ∃ e < 2 ^ 64, Recorded S O blocks e x
/-- **Sessions stand on recorded cards.** A node that starts on a store of such boards, goes on from the head of a chain or takes
a rooted block as final keeps only cards that a block carries for that epoch, and the board of that block is such a board. -/
def Cards : Prop := ∀ L (blocks : Set Block), 2 ≤ L →
  (∀ stored, (∀ s ∈ stored, Backed S O blocks s.2.1 ∧ Backed S O blocks s.2.2) → Shown S O blocks (Records.new stored)) ∧
  ∀ r, Shown S O blocks r → (∀ y, Shown S O blocks (Records.step S O L r y)) ∧ (∀ e, Shown S O blocks (r.stalled e).2) ∧
    (∀ x l b k, (∀ y ∈ x :: l, y ∈ blocks) → Rising (x :: l) → along S O L (x :: l) = some (b, k) → Backed S O blocks b ∧ ∀ z a K,
      Shown S O blocks (r.resume z x.header.height (epochOf L (x.header.height + 1)) (a, b) K)) ∧
    ∀ base seen, Rooted S O L base seen r → (∀ y, y ∈ base ∨ y ∈ seen → y ∈ blocks) → ∀ (h : Header) z K, ∀ a ∈ r.blocks z,
      h.height.val = a.height → Backed S O blocks a.board ∧ Shown S O blocks (r.finalized L h z K a.board).2
/-- **A built record passes**, with any filler behind it, if no offer is empty. -/
def Built : Prop := ∀ L (r : Records) (parent h : Header) retirements cards K filler, 2 ≤ L → r.committee = some K →
  (∀ e, retirements e ≠ some [] ∧ cards e ≠ some []) → h.height.val = parent.height.val + 1 →
  h.domain = (if parent.IsTurn then digest S parent else parent.domain) → ∀ a ∈ r.blocks (digest S parent).1,
  ∃ record ∈ r.build S O L parent retirements cards, (a.board.after S O L K h (record ++ filler)).isSome
/-- The store holds D while the node stands at height h, where B gives the board after the final block of each height. -/
def Stands (L : ℕ) (B : ℕ → Board) (h : ℕ) (r : Records) (D : ℕ × Board × Board) : Prop :=
  r.stored = (D.1, B h) ∧ Fits L h D.1 ∧ found h (some D) = (D.1, B h) ∧ (D.1 = h + 1 → D.2.2 = B (h + 1))
/-- **The store gives the board back.** When the next block is final and its write is done, the node stands one higher. If it
stops then, it finds its board again, whether the chain's own store has kept that block or not. -/
def Durable : Prop := ∀ L B h r D (hd : Header) x K, 2 ≤ L → hd.height.val = h + 1 → Stands L B h r D →
  let y := r.finalized L hd x K (B (h + 1))
  let E := y.1.write.elim D fun w => (h + 1, w)
  Stands L B (h + 1) y.2 E ∧ ∀ k ∈ [h, h + 1], ∀ (q : Records) z e K', Stands L B k (q.resume z k e (found k (some E)) K') E

/-! ## Votes -/
section
variable [Lock]
/-- A call on the holding: for a notarize vote, or for a finalize vote with the notarization that the node knows. -/
inductive Cast
  | row (i : ℕ) (locked : Bool) (view : ℕ) (M : Bytes)
  | share (i view : ℕ) (M : Bytes) (known : Option (Bytes × Refine.Freshet.Spec.Opened))
/-- The kind of vote, its view and its message. -/
def Cast.on : Cast → Bool × ℕ × Bytes
  | .row _ _ view M => (false, view, M)
  | .share _ view M _ => (true, view, M)
/-- What a vote commits to: the mark of a plain vote, the digest of the message under a row, or μ under a share. -/
def Cast.mark (T : Table) (tab : Bytes) : Cast → Option Bytes → Option Bytes
  | _, none => some Refine.Freshet.Spec.plain
  | .row _ _ _ M, some _ => some (Refine.Freshet.Spec.digest O tab M)
  | .share _ _ _ known, some _ => known.bind fun k => (k.2.challenge O T).toOption.map (·.mu)
/-- The calls in order on one loaded holding, with what each gave. -/
def castAll (s : Setting) (T : Table) (h : Holding) : List Cast → List (Cast × Option (Option Bytes))
  | [] => []
  | c :: l =>
    let r := match c with
      | .row i locked view M => row O h T i locked view M
      | .share i view M known => share O s h T i view M known
    (c, r.1) :: castAll s T r.2 l
/-- **One value for each kind of vote and view**, over all calls on one loaded holding. Rows of a covered view are on one digest and
shares on one μ, neither stands beside a plain vote of its kind, and a repeated call gives the same bytes. Digests and μ are taken
to differ from the two marks. Two plain votes are barred by the engine alone. A restart loads the holding with no marks, and the
engine's journal of votes, which lies outside, must then bar a second vote. -/
def OneVote : Prop := ∀ s (h : Holding) T (calls : List Cast), h.first.length = T.terms.views → h.second.length = T.terms.views →
  (∀ c ∈ calls, T.terms.viewOf c.on.2.2 = .ok c.on.2.1 ∧ (T.terms.place c.on.2.1).toBool ∧
    ∀ v ∈ c.mark O T h.tab (some []), v ≠ zeros 64 ∧ v ≠ Refine.Freshet.Spec.plain) →
  (castAll O s T h calls).Pairwise fun a b => a.1.on.1 = b.1.on.1 → a.1.on.2.1 = b.1.on.2.1 → ∀ x ∈ a.2, ∀ y ∈ b.2,
    a.1.mark O T h.tab x = b.1.mark O T h.tab y ∧ (a.1 = b.1 → x = y)
/-- **Rows and shares have their lengths.** -/
def Sized : Prop := ∀ (h : Holding) T i view M x, (∀ k, (row O h T i k view M).1 = some (some x) → x.length = T.s.firstLen) ∧
  ∀ s known, (share O s h T i view M known).1 = some (some x) → x.length = T.s.secondLen
/-- **A share leaves on a head that was read twice.** It is what the holding gives on the noted value and, again, on the value
that the head gives when it is read anew. The model has no faults, so it cannot show what the second computation guards. -/
def ShareRead : Prop := ∀ s (h : Holding) T i view M known x, (share O s h T i view M known).1 = some (some x) →
  h.me = i + 1 ∧ ∃ k ∈ known, ∃ c y z, readClaim O s M k.1 = .ok c ∧ h.finalize O T M k.2 = .ok (x, y) ∧ y.finalize O T M c.accept = .ok (x, z)

/-- The calls of the scheme on the holder of votes and on the notes, and the passing of time. -/
inductive Call
  | hold (p : Proposal) (k : Bool) (votes : List (ℕ × Held)) | passed (p : Proposal) (k : Bool) (c : Cert)
  | knows (p : Proposal) (k : Bool) (c : Cert) | again | voting (view : ℕ) (skips : Bool) (patience : ℕ) | clock (now : ℕ)
def body (p : Proposal) (k : Bool) : Bytes := (if k then Subject.finalize p else .notarize p).body
variable (C : Scope) (enc : Proposal → Bytes)
/-- The certificate passes rule 4 on this proposal. -/
def Passes (p : Proposal) (k : Bool) (c : Cert) : Prop := C.Accepts S O k (message C.d p) (body p k) c
/-- Held votes passed their tests, and certificates passed rule 4. -/
def Call.Fair : Call → Prop
  | .hold p k votes => ∀ v ∈ votes, ∃ x, C.test S k (message C.d p) v.1 (body p k) x = some v.2
  | .passed p k c => Passes S O C p k c
  | _ => True
/-- **The node's own vote passes the tests**, if what it signs verifies at its place, as Party::sign tests before a signature leaves. -/
def OwnPasses : Prop := ∀ (C : Scope) sign k M b made i v h, i < C.s.n →
  (∀ x, ∀ σ ∈ sign x, σ.length = 3309 ∧ Refine.Chain.SignedBy S C.K C.d x i σ) →
  (∀ y ∈ made, y.length = if k then C.s.secondLen else C.s.firstLen) → C.cast sign k M b made = some (v, h) → C.test S k M i b v = some h
/-- One call, where enc is the engine's encoding of a proposal. -/
def Call.run (x : State × Env) : Call → State × Env
  | .hold p k votes => (x.1.hold S O C x.2 p (enc p) k votes).2
  | .passed p k c => x.1.passed S O C x.2 p (enc p) k c (C.opens S O k (message C.d p) c)
  | .knows p k c => ((x.1.knows p.view (message C.d p) k c).2, x.2)
  | .again => (x.1, x.1.again x.2)
  | .voting view skips patience => (x.1, { x.2 with notes := (x.2.notes.votesIn C.s.n C.s.f view skips x.2.now patience).2 })
  | .clock now => (x.1, { x.2 with now })
/-- The scope has its sizes, and the node's table has the terms of the card. Honest vouches give the last, short of a collision. -/
def Scope.Ok : Prop := C.s.Ok ∧ C.K.length = C.s.n ∧ C.tab.length = 64 ∧
  ∀ T ∈ C.session.table, T.Ok ∧ T.s = C.s ∧ T.tab = C.tab ∧ T.terms = C.session.card.terms
/-- **All that the node forms or knows passes rule 4.** With the standard's H, after all fair calls from the start, the holder of
votes has marked no fault, each message to the engine holds a certificate that passes on its proposal, so does each certificate that the node
takes as known, and each head on which it would give a share opened under the signatures of a quorum. No claim says that certificates
form: fair calls on other proposals or on later views can take the room of held votes. -/
def Sound : Prop := ∀ (C : Scope) enc (calls : List Call), Refine.Nilas.IsReal O.toRange.toOracles → Scope.Ok C →
  (∀ c ∈ calls, c.Fair S O C) → let x := calls.foldl (Call.run S O C enc) (.new C.s.n, ⟨⟨fun _ => none, []⟩, [], false, 0⟩)
  x.2.fault = false ∧
  (∀ m ∈ x.2.out, ∃ p k c, m = (if k then 2 else 0) :: (enc p ++ c.bytes) ∧ Passes S O C p k c) ∧
  (∀ (p : Proposal) k c, (x.1.knows p.view (message C.d p) k c).1 = true → Passes S O C p k c) ∧
  ∀ view M, ∀ o ∈ x.2.notes.openedOn view M, ∃ l, C.opened S O M l (o.1.drop 64) = some o
/-- The counts of tests, meetings and decodings are at most b. -/
def AtMost (b : ℕ) (x : State) : Prop := ∀ y ∈ x.gathers, ∀ g ∈ y.2,
  g.rows.tally.tests ≤ b ∧ g.shares.tally.tests ≤ b ∧ g.shares.met ≤ b ∧ g.shares.decodings ≤ b
/-- **Counts grow slowly.** A call adds at most 2^14, so the premise Calm holds for the first 2^46 calls. -/
def Counts : Prop := (∀ y, AtMost (2 ^ 60) (stateOf y) → Calm y) ∧ ∀ (C : Scope) enc (calls : List Call) e, Scope.Ok C →
  AtMost (2 ^ 14 * calls.length) (calls.foldl (Call.run S O C enc) (.new C.s.n, e)).1
/-- **The tests are those of freshet.** If S and O test signatures alike, a notarization of form 1 passes exactly if Claim::check
would pass it, and a client's card exactly if Carded::check would pass it on f + 1 vouches and it names this term, this epoch and
view 1. A card that a block recorded, read again with no test of its vouches, which needs ExpandA to end on its keys, would pass Carded::check on the vouches of that block. Other
duties of freshet lie elsewhere: one vote after a restart with the journal, the lock of a block with the chain, and one
setting with the caller. Its games have one session under a note, where tries share one here, so none of its bounds is carried. -/
def Duties : Prop := (∀ pk m σ, S.verify pk (0 :: 0 :: m) σ = O.verify 65 pk (_root_.Nilas.formatted [] m) σ) →
  ∀ (C : Scope) m, C.s.Ok → C.K.length = C.s.n → (∀ y ∈ C.K, y.key.length = 1952) → members O C.s C.K C.d = some m →
  (C.tab.length = 64 → ∀ M l poly o, poly.length = C.s.rowLen →
    (C.opened S O M l poly = some (C.tab ++ poly, o) ↔ checkClaim O C.s m M (C.tab ++ poly ++ l) = .ok o)) ∧
  ∀ e card k, (keys S O C.K C.d e card = some k ↔
    checkCard O C.s m (C.s.f + 1) card = .ok k ∧ k.terms.note = note C.d e ∧ k.terms.first = 1) ∧
    ∀ count, ∀ r ∈ vouched S O C.K C.d e count card, recorded C.s.n C.d e (card.take r.1) = some k →
      checkCard O C.s m count (card.take r.2) = .ok k
end

/-! ## The preparation -/

def Partial.Good (p : Partial) : Prop := Rises p.pieces ∧ ∀ z ∈ p.pieces, Piece.Whole ⟨p.head, p.total, z.1, z.2⟩
def heldBytes (A : Arrivals) (k : ℕ × ℕ) : ℕ := ((A k).toList.flatMap fun p => p.pieces.map (·.2.length)).sum
/-- **Pieces join, and take room as they come.** A whole message has the stated length and holds each piece at its place. What
is held for a kind grows by the data that came at most, and stays below the length of its message. -/
def Joins : Prop := ∀ (A : Arrivals) (x : Piece), (∀ k, ∀ p ∈ A k, Partial.Good p) → x.Whole → let k := (x.head.kind, x.head.about)
  (∀ y ∈ (A.take x).1, y.length = x.total ∧ cut y x.place 32768 = x.data ∧ ∀ p ∈ A k, p.head = x.head → p.total = x.total →
    ∀ z ∈ p.pieces, z.1 ≠ x.place → cut y z.1 32768 = z.2) ∧
  ∀ j, heldBytes (A.take x).2 j ≤ heldBytes A j + (if j = k then x.data.length else 0) ∧
    ∀ p ∈ (A.take x).2 j, Partial.Good p ∧ (j = k → x.total ≠ x.data.length → heldBytes (A.take x).2 j < p.total)
/-- The network with a record of the bytes that it took. -/
def counted {σ : Type} (send : Pipe.Net σ) : Pipe.Net (σ × ℕ) := fun s i m =>
  ((send s.1 i m).1, (send s.1 i m).2, s.2 + if (send s.1 i m).1 then m.length else 0)
/-- **The pace.** Turns end in one state. The bytes that leave in a call are paid from the credit, which is at most the credit
before plus rate times the time since, and at most four times rate plus one piece. -/
def Paced : Prop := ∀ σ (send : Pipe.Net σ) now rate wait (p : Pipe) s,
  (∀ y z, Pipe.Turns send now wait 0 (p, s) y → Pipe.Turns send now wait 0 (p, s) z → y = z) ∧
  ∀ q t sent, Pipe.Turns (counted send) now wait 0 (p.gain now rate, s, 0) (q, t, sent) →
    sent + q.credit ≤ p.credit + rate * (now - p.pumped) ∧ sent + q.credit ≤ 4 * rate + 32795
/-- **Tries.** A try begins on the empty invitation of its coordinator, as one of the tries 0 to f that is due and not past,
while no card is ready. Once a table is recorded all tries are past. A piece takes room only within the bound of its kind. -/
def Tries : Prop := ∀ plan gate sender peers (h : Head) total carded now patience,
  (route plan gate sender peers h total carded now patience = .begin → h.kind = 0 ∧ total = 0 ∧ carded = false ∧
    sender = some (coordinator h.epoch h.attempt peers) ∧
    ∃ x ∈ plan, x.epoch = h.epoch ∧ x.term = h.term ∧ x.tried ≤ h.attempt ∧ h.attempt ≤ x.due now patience ∧
      h.attempt ≤ x.group.s.f) ∧
  (route plan gate sender peers h total carded now patience = .take →
    ∃ x ∈ plan, x.epoch = h.epoch ∧ x.term = h.term ∧ total ≤ longest x.group x.shape h.kind)

end Refine.ChainLocked
