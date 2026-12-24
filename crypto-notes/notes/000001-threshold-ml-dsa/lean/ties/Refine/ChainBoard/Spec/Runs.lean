import Refine.ChainBoard.Spec.Board

/-!
# Runs of the board, and the claims of Consensus.Receipts on them

A run starts at the height h₀ that opens a session, and es k holds the entries of the block of height h₀ + k. Simulates
says that the boards of a run are those of the model. Holders, Counts, Supplied and Windows say again, on the boards of
a run alone, what the model's theorems of these names say. As there, the premises on honest members hold for each entry
that names an honest signer, so a forged signature is a case that they leave out, and the premise on time assumes that
each honest entry is sent in time, fits its step and the bound on its size, and enters a block.
-/

noncomputable section
namespace Refine.ChainBoard.Spec

open Finset Classical
open Consensus.Receipts (Stage Kind faults quorum)

/-- The sizes are those of the model, and each bound step that can be posted has parts. -/
def Rules.Fits (R : Rules) : Prop :=
  0 < R.n ∧ R.f = faults R.n ∧ R.t = quorum R.n ∧ 0 < R.maxPart 2 ∧ 0 < R.maxPart 18 ∧ (0 < R.keys → 0 < R.maxPart 20)

/-- E blocks pass after the one that opens the session, and the counter of rounds stays below its cap. -/
structure Run (R : Rules) (w h₀ E : ℕ) (es : ℕ → List Entry) (s : ℕ → Session) : Prop where
  fits : R.Fits
  opens : s 0 = Session.start R h₀
  passes : ∀ k < E, (s k).block w (h₀ + k + 1) (es (k + 1)) = some (s (k + 1))
  room : (s E).round < 65535

/-- A round takes two blocks or more to close, and a session takes two roots at most, so 131,000 heights leave room. -/
def Rounds : Prop := ∀ R w h₀ E (es : ℕ → List Entry) (s : ℕ → Session), s 0 = Session.start R h₀ →
  (∀ k < E, (s k).block w (h₀ + k + 1) (es (k + 1)) = some (s (k + 1))) → 2 * (s E).round ≤ E + 6

/-! ## The model's view -/

section
variable (R : Rules) (name : Post → ℕ) (label : ℕ × Dig → ℕ)

/-- Party j is the model's member j - 1. -/
def members (S : Parties) : Finset (Fin R.n) := univ.filter fun i => i.val + 1 ∈ S
def member (j : ℕ) : Option (Fin R.n) := if h : 1 ≤ j ∧ j ≤ R.n then some ⟨j - 1, by omega⟩ else none
def modelPost (p : Post) : Consensus.Receipts.Post :=
  ⟨name p, if BoundStep p.step then .bound else if 0 < R.maxPart p.step then .parted else .plain⟩
def modelEntry : Entry → Option (Consensus.Receipts.Entry R.n)
  | .post r j p _ => (member R j).map (.post r · (modelPost R name p))
  | .heads r j H P _ => (member R j).map (.heads r · (members R H) (members R P))
  | .shows r j size d _ => (member R j).map (.shows r · (label (size, d)))
  | .bundles r j B _ => (member R j).map (.bundles r · (members R B))
  | .root .. => none
/-- For each height, the number of roots in the block and the entries after the last of them. -/
def blocks (es : ℕ → List Entry) : Consensus.Receipts.Blocks R.n where
  roots k := (es k).countP (·.place.isNone)
  entries k := ((es k).rtakeWhile (·.place.isSome)).filterMap (modelEntry R name label)

/-- The place a holds what the model's round d holds for member i. -/
def Tells (d : Consensus.Receipts.Round R.n) (i : Fin R.n) (a : Place) : Prop :=
  d.posts i = some (modelPost R name a.post) ∧ members R a.heads = d.named i ∧ members R a.owed = d.owed i ∧
    a.shown.map label = d.shows i ∧ members R a.bundles = d.namedBundle i ∧
    a.heads ⊆ Icc 1 R.n ∧ a.owed ⊆ Icc 1 R.n ∧ a.bundles ⊆ Icc 1 R.n
/-- The places are those of the members in S, and tell what d holds. -/
def Lists (d : Consensus.Receipts.Round R.n) (S : Finset (Fin R.n)) (posts : ℕ → Option Place) : Prop :=
  (∀ i : Fin R.n, ((posts (i.val + 1)).isSome ↔ i ∈ S) ∧ ∀ a ∈ posts (i.val + 1), Tells R name label d i a) ∧
    ∀ j ∉ Icc 1 R.n, posts j = none

/-- The session s after height h₀ + k shows the model's board b after height k. It keeps the posts of all senders until
heads ends and of those that stand after it, the readers of the running stage, and the counted posts of a round that
this height closed. -/
def Shows (h₀ k : ℕ) (s : Session) (b : Consensus.Receipts.Board R.n) : Prop :=
  s.round = b.round ∧ s.stage = b.stage ∧ s.since = h₀ + b.since ∧ members R s.participants = b.now.participants ∧
  Lists R name label b.now (if rank s.stage ≤ 1 then b.now.senders else b.now.standing R.t) s.posts ∧
  members R s.readers = (match s.stage with | .heads => b.now.readers | .bundles => b.now.lateReaders | _ => ∅) ∧
  (s.closed.isSome ↔ ∃ d ∈ b.closed, d.height = k) ∧
  ∀ c ∈ s.closed, ∃ d ∈ b.closed.head?, d.height = k ∧ d.round + 1 = s.round ∧
    Lists R name label d.data (d.data.counted R.t) c
end

/-- Under any names for posts and bundles, the boards of a run show those of the model's run on the same blocks. -/
def Simulates : Prop := ∀ R w h₀ E es s name label, Run R w h₀ E es s → ∀ k ≤ E,
  Shows R name label h₀ k (s k) (Consensus.Receipts.run (quorum R.n) w (blocks R name label es) k)

/-! ## The claims on a run -/

/-- What members have come to hold: head j p says that j got the head of the post p, and part j p i that it got the
part for reader i that this head names. It is any relation, so the claims count receipts. That two holders of one digest
hold the same bytes, but for a collision, is not stated here. -/
structure Data where
  head : ℕ → Post → Prop
  part : ℕ → Post → ℕ → Prop

section
variable (R : Rules) (w h₀ E : ℕ) (es : ℕ → List Entry) (s : ℕ → Session) (honest : Parties) (D : Data)
  (live : ℕ → Prop)

/-- The honest members are parties, and at most f parties are not honest. -/
def Few : Prop := honest ⊆ Icc 1 R.n ∧ #(Icc 1 R.n \ honest) ≤ R.f

/-- An honest reader names only heads and own parts that it holds, and a bundle only if it holds the head and all owed
parts. -/
def Truthful : Prop := ∀ k < E, ∀ e ∈ es (k + 1),
  match e with
  | .heads _ j H P _ => j ∈ honest → (∀ i ∈ H, ∀ a ∈ (s k).posts i, D.head j a.post) ∧
      ∀ i ∈ P, ∀ a ∈ (s k).posts i, D.part j a.post j
  | .bundles _ j B _ => j ∈ honest →
      ∀ i ∈ B, ∀ a ∈ (s k).posts i, D.head j a.post ∧ ∀ x ∈ a.owed, D.part j a.post x
  | _ => True

/-- Round x has more than f bound posts, or more than f posts with parts, on some board. -/
def BoundRound (x : ℕ) : Prop := ∃ k ≤ E, (s k).round = x ∧ (s k).bound ≠ ∅
def PartedRound (x : ℕ) : Prop := ∃ k ≤ E, (s k).round = x ∧ R.f < #(s k).parted
/-- A block holds j's receipt for the heads of round x. -/
def Read (x j : ℕ) : Prop := ∃ k < E, ∃ e ∈ es (k + 1), e.place = some (x, .heads, j)

/-- More than f honest readers that name the head hold it, at most f parties do not name it, and at most f parts are
owed. -/
def Stands (a : Place) : Prop :=
  R.f < #((honest ∩ a.heads).filter (D.head · a.post)) ∧ #(Icc 1 R.n \ a.heads) ≤ R.f ∧ #a.owed ≤ R.f

/-- With true receipts, each post stands whose head is held and that owes f parts at most, and so does each post that
is left after heads. Each post that counts stands, more than f honest readers hold all parts that it owes, and if it is
a bound post of a bound round, each honest member whose receipt is in holds its part or is owed it. -/
def Holders : Prop := ∀ R w h₀ E es s honest D, Run R w h₀ E es s → Few R honest → Truthful E es s honest D →
  ∀ k ≤ E, (∀ i, ∀ a ∈ (s k).posts i, 2 ≤ rank (s k).stage ∨ (s k).Held a.heads ∧ #a.owed ≤ R.f → Stands R honest D a) ∧
    ∀ c ∈ (s k).closed, ∀ i, ∀ a ∈ c i, Stands R honest D a ∧
      (a.owed ≠ ∅ → R.f < #((honest ∩ a.bundles).filter fun j => D.head j a.post ∧ ∀ x ∈ a.owed, D.part j a.post x)) ∧
      (BoundRound E s ((s k).round - 1) → BoundStep a.post.step →
        ∀ j ∈ honest, Read E es ((s k).round - 1) j → D.part j a.post j ∨ j ∈ a.owed)

/-- The rounds in which honest members post are live. In each block of a live round that holds no root, the receipts
of honest readers name all data of honest senders, and if the stage still runs at its deadline, each honest member that
has to act in it has its entry in a block up to that height. -/
def Timely : Prop := ∀ k < E, (∀ e ∈ es (k + 1), e.place.isSome) → live (s k).round →
  (∀ e ∈ es (k + 1), match e with
    | .heads _ j H P _ => j ∈ honest → honest ∩ (s k).senders ⊆ H ∧ honest ∩ (s k).bound ⊆ P
    | .bundles _ j B _ => j ∈ honest → honest ∩ (s k).shown ⊆ B
    | _ => True) ∧
  ((s k).since + w = h₀ + k + 1 → ∀ j ∈ honest, ((s k).stage = .shows → j ∈ (s k).owing) →
    ∃ g ∈ Icc 1 (k + 1), ∃ e ∈ es g, e.place = some ((s k).round, (s k).stage, j))

/-- On a timely chain, in each live round that closes, each honest post counts and owes no honest reader, the honest
receipts are in if the round has parts, and the round takes two windows at most, or four if it is bound. Honest members
stay participants, and no stage of a live round outlasts its deadline. -/
def Counts : Prop := ∀ R w h₀ E es s honest live, Run R w h₀ E es s → 0 < w → Few R honest → live 1 →
  Timely w h₀ E es s honest live → ∀ k ≤ E,
    (∀ c ∈ (s k).closed, ∀ x, x + 1 = (s k).round → live x → (∀ j ∈ honest, ∃ a ∈ c j, Disjoint a.owed honest) ∧
      (PartedRound R E s x → ∀ j ∈ honest, Read E es x j) ∧
      ∀ g, g ≤ E → (s g).round = x → k ≤ g + (if BoundRound E s x then 4 else 2) * w) ∧
    honest ⊆ (s k).participants ∧ (live (s k).round → h₀ + k < (s k).since + w)

/-- On a timely chain with true receipts, take any post that counts in a live round. More than f honest readers hold its
head, and if it is a bound post of a bound round, each honest member holds its part, or is owed it and more than f
honest readers of the bundle hold it. -/
def Supplied : Prop := ∀ R w h₀ E es s honest D live, Run R w h₀ E es s → 0 < w → Few R honest → live 1 →
  Truthful E es s honest D → Timely w h₀ E es s honest live →
  ∀ k ≤ E, ∀ c ∈ (s k).closed, ∀ x, x + 1 = (s k).round → live x → ∀ i, ∀ a ∈ c i,
    R.f < #((honest ∩ a.heads).filter (D.head · a.post)) ∧
    (BoundRound E s x → BoundStep a.post.step → ∀ j ∈ honest, D.part j a.post j ∨
      j ∈ a.owed ∧ R.f < #((honest ∩ a.bundles).filter (D.part · a.post j)))

/-- On a timely chain, let round r run at height h₀ + g, let the m rounds from r be live with at most c of them bound,
and let no root overtake them. Then each of them has closed 2 (m + c) windows later. -/
def Windows : Prop := ∀ R w h₀ E es s honest live g m c, Run R w h₀ E es s → 0 < w → Few R honest → live 1 →
  Timely w h₀ E es s honest live →
  let r := (s g).round
  (∀ x ∈ Ico r (r + m), live x) →
  (∀ k, g ≤ k → k < E → (∃ e ∈ es (k + 1), e.place = none) → r + m ≤ (s k).round) →
  #((Ico r (r + m)).filter (BoundRound E s)) ≤ c → g + 2 * (m + c) * w ≤ E →
  ∀ x ∈ Ico r (r + m), ∃ k ≤ g + 2 * (m + c) * w, (s k).closed.isSome ∧ (s k).round = x + 1

/-- The case of the table. Before it is named, no post fits after round 9, and only round 2 can be bound. So on a timely
chain the first m rounds, if they are live and no root overtakes them, close within 2 (m + 1) windows, which are 20 for
nine rounds. No claim says that a root then comes. For keys a join fits in each round, so the counts of rounds in a
batch do not follow from the board. -/
def TableWindows : Prop :=
  (∀ (s : Session) r j p sig, s.roots.table = none → s.Admits (.post r j p sig) → r ≤ 9 ∧ (BoundStep p.step → r = 2)) ∧
  ∀ R w h₀ E es s honest live m, Run R w h₀ E es s → 0 < w → Few R honest → live 1 → Timely w h₀ E es s honest live →
    (∀ x ∈ Icc 1 m, live x) → (∀ k < E, (∃ e ∈ es (k + 1), e.place = none) → m < (s k).round) →
    2 * (m + 1) * w ≤ E → ∀ x ∈ Icc 1 m, ∃ k ≤ 2 * (m + 1) * w, (s k).closed.isSome ∧ (s k).round = x + 1

/-- A root that the board names stood in a block and passed its test, and it stays. The last block of the epoch hands
the roots on, and other blocks keep those of the running epoch. -/
def Rooted : Prop :=
  (∀ R w h₀ E es s, Run R w h₀ E es s → ∀ k ≤ E,
    (∀ r ∈ (s k).roots.table, (s E).roots.table = some r ∧ ∃ g ∈ Icc 1 k, ∃ cover proof, .root r cover proof ∈ es g ∧
      R.TableSigned r proof ∧ ∃ size ∈ R.tableSize r cover, (s k).roots.size = size % 2 ^ 32) ∧
    ∀ q ∈ (s k).roots.keys, (s E).roots.keys = some q ∧ ∃ r ∈ (s k).roots.table, ∃ g ∈ Icc 1 k, ∃ proof,
      .root q [] proof ∈ es g ∧ R.KeysSigned r q proof) ∧
  ∀ (b : Board) w h last opens r, ∀ b' ∈ b.step w h last opens r,
    if last then b'.running = b.next ∧ b'.session = none else b'.running = b.running
end

/-- A leader's entries pass as a block, are 1,024 at most, and fit the room unless there is one alone. If an entry of the
pool counts, the block holds an entry, and if a root counts, the block begins with a root. -/
def Builds : Prop := ∀ (s : Session) w h pool room, (s.block w h (s.fill h pool room)).isSome ∧
  (s.fill h pool room).length ≤ 1024 ∧ (∀ e ∈ s.fill h pool room, e ∈ pool) ∧
  (((s.fill h pool room).map Entry.size).sum ≤ room ∨ (s.fill h pool room).length = 1) ∧
  ∀ e ∈ pool, (s.apply h e).isSome → ∃ x ∈ (s.fill h pool room).head?, (e.place = none → x.place = none)

end Refine.ChainBoard.Spec
