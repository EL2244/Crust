import MoulinHelped.Counted.Forgery
import MoulinHelped.Adaptive.Model.Game
/-! # Helped Moulin: the game with falls, read through finite codes

A fall is an adaptive corruption. A program of the step machine meets the adversary through codes of finite size, while the game with
falls holds vectors of any length and functions on all parties. This file fixes how the adversary writes a move and how it reads a
reply. The layer front turns each written call into one call of the game. So an adversary of this file is an adversary of the game,
with the same numbers of moves and oracle calls. Beside H and ExpandA, the oracle tie gives the 21 rows of weights that tie the two
sharings of s₁. A tag is an entry in the game's log of authentication tags. The tag test is a different matter. It tests the
tagged shares of a key at the end of a key generation or resharing.

What the adversary writes. A vector is the list of its first values, and the rest is 0. A value for each party is a list of parties with
their values. The rows of the audit are one string of bits with the distance between two rows. Tidy states the bounds: 2^22 places of a
vector, 2^21 of a stream, 256 parties, 32 attempts, 64 candidates, and bounds on nonces, numbers, rows and strings. Adaptive/Counted/Unread
shows one direction for vectors, streams, private parts, rows and dithers. If a party goes on, its messages and outputs do not depend on
what lies past the bounds. A longer entry can still make a party abort. The rest is read from the steps by hand. A step that reads attempts
or candidates fails past their bounds. Longer nonces, requests and aux in a reply change only transcripts and session identifiers, and a run
goes on under them. The bounds on the message to sign and on the pad that a move of four rounds names are premises.

What the adversary reads. A vector is laid out as a table of its first 2^22 values. With each move of a party but an abort, a peek and a
move of four rounds, the adversary names up to 256 parties, whose entries and deals it reads in the reply. A message of four rounds is one
vector, and a fall shows each padded message beside its transcript. A look shows the tags and the number of runs before the commit points.
A watch shows the later tags, the number of later runs, the last step of one of them and all public keys. A peek shows the step that a
phase of four rounds would send next. A call of tie gives one of the 21 rows.

What is cut. Only the answer to abort is a disclosure (Adaptive/Counted/Front). A disclosure and a fall show streams and private parts for
the parties of the session alone. No step of the session reads the others. They are the adversary's own words, or uniform streams that
exist only because the game draws a table for all pairs of parties. For the pads of a round of four a fall shows the streams of the one
use that pads read, in both orders, with each signer. The other 37 uses and the streams with parties that do not sign are uniform, and no
round reads them (PadReads in Adaptive/Counted/Front). A step of the tag test leaves out its map to the tagged share, which the task and the
transcript fix (TagMap in Adaptive/Counted/Unread). It shows the first 16 values mod P and the first 32 mod q of its sums. The rest is the
adversary's own reply, which the test does not read. A tag shows its entries for the parties of the session, and the others are 0 or copies
of these. A reply leaves out the entries and deals of parties that the move does not name, a watch the last steps of the other runs, and tie
the other rows.

The step from the game is by hand and in no claim. An adversary of the game whose moves are all readings of tidy calls has a twin behind the
front with the same chance. The twin names the parties of the session with each move, rebuilds the map of a step of the tag test, makes one
watch after each move, and makes 21 calls for all rows of tie. In superposition it fetches the 21 rows in one layer and clears them by 21
more calls in a second, since the adversary may apply any function to the whole answer. One layer serves only where its register holds the
rows side by side. So the twin has up to twice the moves and 21 times the classical calls, or 42 times the calls in superposition in twice
the layers, and 2^80 moves behind the front stand for 2^79 moves of the game. All numbers of moves and calls in the counted claims are those
behind the front.

The twin also draws the cut streams itself and keeps them, since the falls of two signers of a round show the same streams. A disclosure or
a fall has up to 38 of them each way with each of the n parties, for each session and round that it shows. So its work grows with n, which
only the premise n < 2^256 bounds. Made whole at 2^23 committees of 128, for 2^71 runs with 128 rounds each that 63 falls show, these draws
reach about 2^141.2 pairs of values (by hand), and 2^118.2 at n = 128. The first figure passes the count of steps in the first row of
Adaptive/Counted/Numbers by about 7 bits, and at one step a pair it voids the sum there at 164.3. At the library's fee of 67 steps a pair it
is about 2^147.3 steps, which leaves about 2^-10.5 at 181.0, or 2^-9.5 for two advantages. At this fee the draws void the sum at 164.3 from
2^17 committees on. A twin that draws each value at its first read may pay less, and these figures are not for such a twin.

The twin covers no other moves, such as one with a vector or a pad that has no end. A move may fit each bound and still be no reading.
Row g + 1 of the audit is row g moved by the distance between rows, so 40 rows with 0 past their ends are no reading unless they overlap.
The game's aux is a list of numbers, and a written aux holds bytes alone. Two coordinators of this development lie outside. The honest
coordinator of MoulinHelped/Model/Coordinator sends rows that are periodic and a word that has no end. The relay on bytes
(Adaptive/OnBytes/Model/Wire) reads rows from a stream of 2^28 bits, puts numbers past 2^512 into the nonces, and puts the whole common part
into aux, which passes B = 2^24 bits at 32 attempts (computed). In each reply of a phase of four rounds it also puts the mark 256 into aux,
which is no byte. So the twin does not cover an adversary that runs one batch as these two do, and the count does not carry over to bytes.
Witness/Outside shows the facts on rows, words and aux. Tidy moves still write each choice of the 40 · 2^17 bits that the audit reads
(Witness/Spec). -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted
open Classical Finset Shared.Games Moulin.Proof Common Cost Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open Shared.Gauss (Key)
variable {G : Setup} {α β γ : Type}

/-! ## Codes of values -/
instance : Data (Finset (Party G)) := ⟨fun s => code (s.sort (· ≤ ·))⟩
instance : Data KeyInfo := ⟨fun x => code (x.runNo, x.keyNo, x.committee, x.rho, x.t)⟩
instance : Data Size := ⟨fun K => code (K.attempts, K.slots, K.holderCount, K.signers.sort (· ≤ ·))⟩
instance : Data (Task G) := ⟨fun
  | .keygen ρ => code (0, ρ) | .batch S key K => code (1, S, key, K) | .reshare S key ρ => code (2, S, key, ρ)⟩
instance : Data Win := ⟨fun
  | .forged n m σ => code (0, n, m, σ) | .key n s => code (1, n, s) | .shareModP n x => code (2, n, x) | .shareModQ n y => code (3, n, y)⟩
instance : Data Use := ⟨fun
  | .point b => code (0, b) | .deal b => code (1, b) | .opening n => code (2, n) | .rounding => num 3 | .online => num 4⟩
/-- A tree is its own code. -/
scoped instance : Data Val := ⟨id⟩

/-! ## What the adversary writes -/
/-- The vector with the first values l. -/
def vector (l : List Twin) : Vals := fun n => l.getD n 0
/-- The first value that l gives for party j, or x. -/
def given (x : β) (l : List (Party G × β)) (j : Party G) : β := (l.lookup j).getD x
/-- The streams of an ordered pair of parties, for the uses in the list. -/
abbrev Strand := List (Use × List Twin)
def Strand.read (l : Strand) : PairStreams := fun u g => vector ((l.lookup u).getD []) g
/-- The broadcast part of a reply. -/
structure Cast (G : Setup) where
  (sum word : List Twin) (list : List (Party G × List Twin)) (nonces : List (Party G × (ℕ ⊕ ℕ))) (sid : Dig) (audited : List ℕ)
  (stride : ℕ) (rows : List Bool) (request : List ℕ × Bytes) (fast : Bool) (aux : Bytes)
def Cast.read (r : Cast G) : Broadcast G where
  sum := vector r.sum
  word := vector r.word
  list j := vector (given [] r.list j)
  nonces := given (.inr 0) r.nonces
  sid := r.sid
  audited := r.audited.toFinset
  rows g n := r.rows.getD (r.stride * g + n) false
  request := r.request
  fast := r.fast
  aux := r.aux.map (·.val)
/-- The private part of a reply. -/
structure Direct (G : Setup) where
  (named : List (Party G × Strand × Strand)) (plain kept : List (Party G × List Twin)) (spoiled : List (Party G))
def Direct.read (p : Direct G) : Private G where
  named j := (p.named.lookup j).map fun y => (y.1.read, y.2.read)
  received b j := vector (given [] (if b then p.kept else p.plain) j)
  spoiled := p.spoiled.toFinset
instance : Data (Cast G) := ⟨fun r => code (r.sum, r.word, r.list, r.nonces, r.sid, r.audited, r.stride, r.rows, r.request, r.aux, r.fast)⟩
instance : Data (Direct G) := ⟨fun p => code (p.named, p.plain, p.kept, p.spoiled)⟩
/-- The adversary's calls: queries of H, ExpandA and a row of tie, the moves of the game, and falls. The list l names the parties
whose entries it reads in the reply. -/
inductive Call (G : Setup)
  | h (y : Bytes) | a (rho : Key) | tie (sid : Dig) (ω : Omega) (i : Fin 21)
  | start (j : Party G) (t : Task G) (l : List (Party G)) | reply (c : ℕ) (r : Cast G) (p : Direct G) (l : List (Party G))
  | abort (c : ℕ) | look | next (c : ℕ) (r : Cast G) (p : Direct G) (l : List (Party G))
  | sign (c : ℕ) (ts : List ℕ) (msg : Bytes) (l : List (Party G)) | watch (c : ℕ) | fall (j : Party G)
  | fastSign (c : ℕ) (ts : List ℕ) (msg : Bytes) (x : List Twin) | fastNext (c : ℕ) (r : Cast G) (x : List Twin) | peek (c : ℕ) (r : Cast G)
abbrev Call.Reply : Call G → Type | h _ => Out | a _ => Mat | tie .. => Vec 5 (Fin 256) | _ => Val
/-- Queries are of the kinds 0 to 2, and moves of kind 3. -/
def Call.kind : Call G → ℕ | h _ => 0 | a _ => 1 | tie .. => 2 | _ => 3
def Call.isOra (z : Call G) : Bool := z.kind < 3
/-- The moves whose reply is one message of a party or one step. -/
def Call.spoken : Call G → Bool | start .. | reply .. | abort _ | next .. | sign .. | fastSign .. | fastNext .. | peek .. => true | _ => false
instance : Data (Call G) := ⟨fun
  | .start j t l => code (1, j, t, l) | .reply c r p l => code (2, c, r, p, l) | .abort c => code (3, c) | .look => code (4, ())
  | .watch c => code (5, c) | .next c r p l => code (6, c, r, p, l) | .sign c ts m l => code (7, c, ts, m, l) | .fall j => code (8, j)
  | .h y => code (9, y) | .a rho => code (10, rho) | .tie sid ω i => code (11, sid, ω, i)
  | .fastSign c ts m x => code (28, c, ts, m, x) | .fastNext c r x => code (29, c, r, x) | .peek c r => code (30, c, r)⟩
instance : ∀ z : Call G, Data z.Reply := fun z => by cases z <;> infer_instance
instance : ∀ z : Call G, Nonempty z.Reply := fun z => by cases z <;> first | infer_instance | exact ⟨num 0⟩

/-- At most 256 parties, each with a vector of at most 2^22 values. -/
def Entries (l : List (Party G × List Twin)) : Prop := l.length ≤ 256 ∧ ∀ y ∈ l, y.2.length ≤ 2 ^ 22
def Strand.Tidy (l : Strand) : Prop := l.length ≤ 38 ∧ ∀ y ∈ l, y.2.length ≤ 2 ^ 21
section
variable (B : ℕ)
def Cast.Tidy (r : Cast G) : Prop := r.sum.length ≤ 2 ^ 22 ∧ r.word.length ≤ 2 ^ 22 ∧ Entries r.list ∧
  (r.nonces.length ≤ 256 ∧ ∀ y ∈ r.nonces, y.2.elim (· < 2 ^ 256) (· < 2 ^ 512)) ∧ (r.audited.length ≤ 64 ∧ ∀ c ∈ r.audited, c < 64) ∧
  r.stride ≤ 2 ^ 17 ∧ r.rows.length ≤ 2 ^ 23 ∧ (r.request.1.length ≤ 32 ∧ ∀ τ ∈ r.request.1, τ < 32) ∧
  (code r.request.2).size ≤ B ∧ (code r.aux).size ≤ B
def Direct.Tidy (p : Direct G) : Prop := (p.named.length ≤ 256 ∧ ∀ y ∈ p.named, y.2.1.Tidy ∧ y.2.2.Tidy) ∧ Entries p.plain ∧ Entries p.kept ∧
  p.spoiled.length ≤ 256
/-- A task has at most 2^17 bits, and the numbers of its key lie under 2^256. -/
def Narrow (t : Task G) : Prop := (code t).size ≤ 2 ^ 17 ∧ match t with
  | .keygen _ => True | .batch _ key _ | .reshare _ key _ => key.runNo < 2 ^ 256 ∧ key.keyNo < 2 ^ 256 ∧ key.committee < 2 ^ 256
/-- The bounds on a move, where strings of bytes have at most B bits. -/
def Call.Tidy : Call G → Prop
  | .start _ t l => Narrow t ∧ l.length ≤ 256 | .abort c | .watch c => c < 2 ^ 256
  | .reply c r p l | .next c r p l => c < 2 ^ 256 ∧ r.Tidy B ∧ p.Tidy ∧ l.length ≤ 256
  | .sign c ts m l => c < 2 ^ 256 ∧ (ts.length ≤ 32 ∧ ∀ τ ∈ ts, τ < 32) ∧ (code m).size ≤ B ∧ l.length ≤ 256
  | .fastSign c ts m x => c < 2 ^ 256 ∧ (ts.length ≤ 32 ∧ ∀ τ ∈ ts, τ < 32) ∧ (code m).size ≤ B ∧ x.length ≤ 2 ^ 22
  | .fastNext c r x => c < 2 ^ 256 ∧ r.Tidy B ∧ x.length ≤ 2 ^ 22 | .peek c r => c < 2 ^ 256 ∧ r.Tidy B | _ => True
end

/-! ## What the adversary reads -/
/-- The table of the values of f at the places below n. -/
def tabulated [Data β] (n : ℕ) (f : ℕ → β) : Val := (List.range n).foldl (fun t i => t.put (num i).path (code (f i))) (num 0)
def vec (x : Vals) : Val := tabulated (2 ^ 22) x
def first (n : ℕ) (f : ℕ → β) : List β := (List.range n).map f
/-- The parties of a session. -/
def participants (t : Task G) : List (Party G) := t.parties.sort (· ≤ ·) ++ t.receivers.sort (· ≤ ·)
def uses : List Use := [.point false, .point true, .deal false, .deal true, .rounding, .online] ++ (List.finRange 32).map .opening
/-- The streams of a pair of parties in both orders. -/
def strands (p : PairStreams × PairStreams) : Val := code (uses.map fun u => (tabulated (2 ^ 21) (nth (p.1 u)), tabulated (2 ^ 21) (nth (p.2 u))))
/-- What a party says. A message shows the entries and deals of the parties of l, and a disclosure the streams with those of s. -/
def said (l s : List (Party G)) : Response G → Val
  | .quiet => code (0, ()) | .complaint j => code (2, j)
  | .sent b => code (1, vec b.sum, vec b.toCoordinator, l.map fun j => (vec (b.entry j), vec (b.deal false j), vec (b.deal true j)),
      first 64 b.seeds, vec b.covered)
  | .disclosed keys d => code (3, s.map fun j => strands (keys j), first 64 d)
/-- The parties at which f differs from x, with their values. -/
def offList (x : β) (g : β → γ) (f : Party G → β) : List (Party G × γ) := ((univ.filter fun j => f j ≠ x).sort (· ≤ ·)).map fun j => (j, g (f j))
/-- A broadcast part in one fixed form. Two rows of the audit fix the others. They are laid out to 2^28 places, past the 2^23 bits that a
tidy move writes. -/
def written (r : Broadcast G) : Val := code (vec r.sum, vec r.word, offList 0 vec r.list, offList (.inr 0) id r.nonces, r.sid,
  r.audited.sort (· ≤ ·), tabulated (2 ^ 28) (r.rows 0), tabulated (2 ^ 28) (r.rows 1), r.request, (r.aux.map (Fin.ofNat 256) : Bytes), r.fast)
def told (d : Transcript G) : Val := code (d.task, d.past.map written)
def tagged (τ : Tag G) : Val := code (τ.1, told τ.2.1, (participants τ.2.1.task).map fun j => vec (τ.2.2 j))
/-- A step with its public values. A round of the tag test shows its numbers and the sums that it reads. -/
def stepped : Step → Val
  | .other => code (0, ()) | .commit => code (1, ()) | .w A v => code (2, A, first 32 v)
  | .testValue c => code (3, first 32 c) | .accept v => code (4, first 32 v) | .release v => code (5, first 32 v)
  | .tag k of _ s => code (6, k, of, vec (cut (16, 32) s))
/-- The names of a party's points after the commit point. -/
def outputs : List Output := [.key, .keyMask, .tieMask, .seedCoin, .quotient, .testBits, .macKeys, .tagTest, .part, .pad, .wideMask] ++
  first 32 .nonce ++ first 32 .cross ++ first 32 .noise
/-- What a fall shows, where l lists the tasks of the party's runs. -/
def fallen (l : List (Task G)) (y : Shown G) : Val := code
  (y.rows.map fun x => ((x.1.1, (participants x.1.1).map x.1.2.1, x.1.2.2), (participants x.1.1).map fun j => strands (x.2 j)),
    (l.zip y.prep).map fun x => ((participants x.1).map fun j =>
      ((x.2.1.named j).map strands, vec (x.2.1.received false j), vec (x.2.1.received true j)), first 64 x.2.2),
    y.online.map fun x => (x.1, outputs.map fun o => vec (x.2 o)), y.stored.map fun x => (x.1, vec x.2),
    y.pads.map fun x => (told x.1, (x.1.task.signers.sort (· ≤ ·)).map fun j =>
      (tabulated (2 ^ 21) (nth ((x.2 j).1 .online)), tabulated (2 ^ 21) (nth ((x.2 j).2 .online)))), y.formed.map fun x => (told x.1, vec x.2))

/-- The call of the game that a written call stands for. -/
def Call.act : Call G → Act G
  | h y => .move (.online (.ora (.h y))) | a rho => .move (.online (.ora (.a rho))) | tie sid ω _ => .move (.online (.ora (.tie sid ω)))
  | start j t _ => .move (.start j t) | reply c r p _ => .move (.reply c r.read p.read) | abort c => .move (.abort c) | look => .move .look
  | next c r p _ => .move (.online (.next c r.read p.read)) | sign c ts m _ => .move (.online (.sign c ts m))
  | watch _ => .move (.online .look) | fall j => .fall j | fastSign c ts m x => .move (.online (.fastSign c ts m (vector x)))
  | fastNext c r x => .move (.online (.fastNext c r.read (vector x))) | peek c r => .move (.online (.peek c r.read))
/-- The reply as the adversary reads it, where b lists the runs that have begun, each with its party and task. -/
def Call.shown (b : List (Party G × Task G)) : (z : Call G) → z.act.Reply → z.Reply
  | h _, y | a _, y => y | tie _ _ i, y => y i
  | start _ _ l, y | reply _ _ _ l, y | next _ _ _ l, y | sign _ _ _ l, y => said l [] y
  | abort c, y => said [] (b[c]?.elim [] fun x => participants x.2) y | look, y => code (y.1.map tagged, y.2)
  | watch c, y => code (y.1.map tagged, y.2.1.length, y.2.1[c]?.map stepped, y.2.2)
  | fastSign .., y | fastNext .., y => said [] [] y | peek .., y => stepped y
  | fall j, y => code (y.map (fallen ((b.filter (·.1 = j)).map (·.2))))
/-- A run has begun if its party answers the start with a message. -/
def Call.begun (b : List (Party G × Task G)) : (z : Call G) → z.act.Reply → List (Party G × Task G)
  | start j t _, .sent _ => b ++ [(j, t)] | _, _ => b
/-- The layer that passes each call on to the game with falls. -/
def front (G : Setup) (α : Type) : Layer Unit (Call.Reply (G := G)) α Unit (Act.Reply (G := G)) α :=
  ⟨List (Party G × Task G), Empty, Nothing, (·.elim), fun _ => pure ((), []),
    fun z b => .ask (.inl z.act) fun y => .ret (z.shown b y, z.begun b y), fun a _ => pure a⟩
abbrev Adversary (G : Setup) (α : Type) := Unit → Prog (Call G) Call.Reply α
end MoulinHelped.Adaptive.Counted
