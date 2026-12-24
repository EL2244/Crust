import Mathlib
/-! # A chain with receipts as the log of a session: the model and the claims

The board of a session after each block, as a function of the entries in blocks. No entry needs data to be valid.
Members sign receipts for the data that they hold, and a post counts only with receipts of a quorum.

The model takes more than the chain does. Any step and size may be posted in any round, roots may come at any height,
and an entry that the board refuses is skipped, so each sequence of blocks is a run. There is one chain of final blocks,
signatures and digests are ideal, and no probability appears: what the premises say of honest members holds for each
entry that names an honest signer. The premises on time assume that each honest entry is sent in time, fits its step
and enters a block. Theorem 1 of proofs/simplex-prepared.md derives this from its premises T1 and T2, and section 3 there treats the transfer of data. Neither step is a claim here. -/
namespace Consensus.Receipts
open Finset

/-- A committee of n members bears f faulty ones. -/
def faults (n : ℕ) : ℕ := (n - 1) / 3
/-- Its quorum is T = n - f. -/
def quorum (n : ℕ) : ℕ := n - faults n

/-- A post has no parts, or parts that are decoded through errors, or parts that each reader must get. -/
inductive Kind | plain | parted | bound
  deriving DecidableEq

/-- A post, with the name of its head. -/
structure Post where
  name : ℕ
  kind : Kind
  deriving DecidableEq

inductive Entry (N : ℕ)
  | post (round : ℕ) (sender : Fin N) (p : Post)
  /-- The reader holds the heads of the first set of senders, and its parts from the second. -/
  | heads (round : ℕ) (reader : Fin N) (heads parts : Finset (Fin N))
  /-- The sender names the bundle of the parts that it owes. -/
  | shows (round : ℕ) (sender : Fin N) (name : ℕ)
  | bundles (round : ℕ) (reader : Fin N) (held : Finset (Fin N))
  deriving DecidableEq

inductive Stage | posts | heads | shows | bundles
  deriving DecidableEq

/-- The entries of one round, by their signers. -/
structure Round (N : ℕ) where
  participants : Finset (Fin N)
  posts : Fin N → Option Post := fun _ => none
  first : Fin N → Option (Finset (Fin N) × Finset (Fin N)) := fun _ => none
  shows : Fin N → Option ℕ := fun _ => none
  second : Fin N → Option (Finset (Fin N)) := fun _ => none

namespace Round
variable {N : ℕ} (q : ℕ) (R : Round N)

def senders : Finset (Fin N) := univ.filter fun s => (R.posts s).isSome
def boundSenders : Finset (Fin N) := univ.filter fun s => ∃ p ∈ R.posts s, p.kind = .bound
def partedSenders : Finset (Fin N) := univ.filter fun s => ∃ p ∈ R.posts s, p.kind ≠ .plain
/-- More than f posts are bound. -/
def Bound : Prop := faults N < #R.boundSenders
/-- More than f posts have parts. -/
def HasParts : Prop := faults N < #R.partedSenders
instance : Decidable R.Bound := by unfold Bound; infer_instance
instance : Decidable R.HasParts := by unfold HasParts; infer_instance
/-- The members whose receipts for heads, and for bundles, are in. -/
def readers : Finset (Fin N) := univ.filter fun j => (R.first j).isSome
def lateReaders : Finset (Fin N) := univ.filter fun j => (R.second j).isSome
/-- The readers whose receipts name the head of s. -/
def named (s : Fin N) : Finset (Fin N) := univ.filter fun j => ∃ x ∈ R.first j, s ∈ x.1
/-- The readers to whom s owes a part. -/
def owed (s : Fin N) : Finset (Fin N) :=
  if R.Bound ∧ s ∈ R.boundSenders then univ.filter fun j => ∃ x ∈ R.first j, s ∉ x.2 else ∅
/-- The senders whose head has q receipts and who owe f parts at most. -/
def standing : Finset (Fin N) := R.senders.filter fun s => q ≤ #(R.named s) ∧ #(R.owed s) ≤ faults N
def owing : Finset (Fin N) := (R.standing q).filter fun s => R.owed s ≠ ∅
def shown : Finset (Fin N) := univ.filter fun s => (R.shows s).isSome
/-- The readers whose receipts name the bundle of s. -/
def namedBundle (s : Fin N) : Finset (Fin N) := univ.filter fun j => ∃ x ∈ R.second j, s ∈ x
/-- The senders whose posts count at the close. -/
def counted : Finset (Fin N) := (R.standing q).filter fun s => R.owed s = ∅ ∨ q ≤ #(R.namedBundle s)
end Round

/-- A round that has closed, with its number and the heights at which it opened and closed. -/
structure Closed (N : ℕ) where
  round : ℕ
  start : ℕ
  height : ℕ
  data : Round N

/-- The board: the running round, its stage, the heights at which both began, and the closed rounds, newest first. -/
structure Board (N : ℕ) where
  round : ℕ
  start : ℕ
  stage : Stage
  since : ℕ
  now : Round N
  closed : List (Closed N)

variable {N : ℕ}

/-- Whether the board takes an entry. The number of receipts that hold a piece is q, which is T on the chain. -/
def Board.Admits (q : ℕ) (b : Board N) : Entry N → Prop
  | .post r s _ => r = b.round ∧ b.stage = .posts ∧ s ∈ b.now.participants ∧ b.now.posts s = none
  | .heads r j H P => r = b.round ∧ b.stage = .heads ∧ j ∈ b.now.participants ∧ b.now.first j = none ∧
      H ⊆ b.now.senders ∧ P ⊆ H ∩ b.now.boundSenders
  | .shows r s _ => r = b.round ∧ b.stage = .shows ∧ s ∈ b.now.owing q ∧ b.now.shows s = none
  | .bundles r j S => r = b.round ∧ b.stage = .bundles ∧ j ∈ b.now.participants ∧ b.now.second j = none ∧
      S ⊆ b.now.shown

instance (q : ℕ) (b : Board N) (e : Entry N) : Decidable (b.Admits q e) := by
  cases e <;> unfold Board.Admits <;> infer_instance

def Round.put (R : Round N) : Entry N → Round N
  | .post _ s p => { R with posts := Function.update R.posts s (some p) }
  | .heads _ j H P => { R with first := Function.update R.first j (some (H, P)) }
  | .shows _ s n => { R with shows := Function.update R.shows s (some n) }
  | .bundles _ j S => { R with second := Function.update R.second j (some S) }

def Board.apply (q : ℕ) (b : Board N) (e : Entry N) : Board N :=
  if b.Admits q e then { b with now := b.now.put e } else b

def Board.enter (b : Board N) (s : Stage) (h : ℕ) : Board N := { b with stage := s, since := h }

/-- The next round opens. After round 1 the participants are the senders whose posts counted in it. -/
def Board.close (q : ℕ) (b : Board N) (h : ℕ) : Board N where
  round := b.round + 1
  start := h
  stage := .posts
  since := h
  now := { participants := if b.round = 1 then b.now.counted q else b.now.participants }
  closed := ⟨b.round, b.start, h, b.now⟩ :: b.closed

/-- Each of n roots in the block of height h opens the next round, whatever stage ran. The entries of the round that
it overtakes are dropped. -/
def Board.overtake (b : Board N) (n h : ℕ) : Board N :=
  if n = 0 then b else ⟨b.round + n, h, .posts, h, { participants := b.now.participants }, b.closed⟩

/-- The end of the block of height h, with w heights until a deadline. -/
def Board.advance (q w : ℕ) (b : Board N) (h : ℕ) : Board N :=
  let R := b.now
  match b.stage with
  | .posts =>
    if quorum N ≤ #R.senders ∧ (b.since + w ≤ h ∨ R.participants ⊆ R.senders) then b.enter .heads h else b
  | .heads =>
    if b.since + w ≤ h ∨ R.senders ⊆ R.readers ∨ (¬R.HasParts ∧ ∀ s ∈ R.senders, q ≤ #(R.named s)) then
      if R.owing q = ∅ then b.close q h else b.enter .shows h
    else b
  | .shows =>
    if b.since + w ≤ h ∨ R.owing q ⊆ R.shown then
      if R.shown = ∅ then b.close q h else b.enter .bundles h
    else b
  | .bundles =>
    if b.since + w ≤ h ∨ R.standing q ⊆ R.lateReaders ∨ ∀ s ∈ R.shown, q ≤ #(R.namedBundle s) then b.close q h
    else b

/-- The final blocks: for each height, the number of roots in the block and the entries after the last of them. -/
structure Blocks (N : ℕ) where
  roots : ℕ → ℕ := fun _ => 0
  entries : ℕ → List (Entry N)

/-- The board after each height. The session opens at height 0 with all members as participants. -/
def run (q w : ℕ) (B : Blocks N) : ℕ → Board N
  | 0 => ⟨1, 0, .posts, 0, { participants := univ }, []⟩
  | h + 1 =>
    ((B.entries (h + 1)).foldl (Board.apply q) ((run q w B h).overtake (B.roots (h + 1)) (h + 1))).advance q w (h + 1)

/-- The board that the entries of height h + 1 meet. -/
def before (q w : ℕ) (B : Blocks N) (h : ℕ) : Board N := (run q w B h).overtake (B.roots (h + 1)) (h + 1)

/-! ## Holders, on any network -/

/-- What members have come to hold. head j n says that member j got the head with name n, and part j n i says that it
got the part for reader i that this head names. Where a head leaves a reader out, all who hold the head hold that
reader's empty part. -/
structure Data (N : ℕ) where
  head : Fin N → ℕ → Bool
  part : Fin N → ℕ → Fin N → Bool

/-- An honest reader names only heads and own parts that it holds, and the bundle of s only if it holds the head of s
and the part of each reader to whom s owes one. -/
def Honest (D : Data N) (honest : Finset (Fin N)) (b : Board N) : Entry N → Prop
  | .heads r j H P => j ∈ honest → r = b.round → b.stage = .heads →
      (∀ s ∈ H, ∀ p ∈ b.now.posts s, D.head j p.name) ∧ ∀ s ∈ P, ∀ p ∈ b.now.posts s, D.part j p.name j
  | .bundles r j S => j ∈ honest → r = b.round → b.stage = .bundles →
      ∀ s ∈ S, ∀ p ∈ b.now.posts s, D.head j p.name ∧ ∀ i ∈ b.now.owed s, D.part j p.name i
  | _ => True

/-- Up to height E, the receipts of honest readers are true. -/
def Truthful (q w : ℕ) (B : Blocks N) (E : ℕ) (honest : Finset (Fin N)) (D : Data N) : Prop :=
  ∀ h < E, ∀ e ∈ B.entries (h + 1), Honest D honest (before q w B h) e

/-- More than f honest members whose receipts name the head of s hold it, at most f members do not name it, and s owes
at most f parts. -/
def Stands (R : Round N) (honest : Finset (Fin N)) (D : Data N) (s : Fin N) : Prop :=
  (∃ p ∈ R.posts s, faults N < #((honest ∩ R.named s).filter fun j => D.head j p.name)) ∧
  #(R.named s)ᶜ ≤ faults N ∧ #(R.owed s) ≤ faults N

/-- If s owes parts, more than f honest members whose receipts name its bundle hold its head and all these parts. If the
post is a bound post of a bound round, each honest member whose receipt is in holds its part or is owed it. Nothing is
said of the part of a member whose receipt is not in. -/
def Available (R : Round N) (honest : Finset (Fin N)) (D : Data N) (s : Fin N) : Prop :=
  ∃ p ∈ R.posts s, (R.owed s ≠ ∅ → faults N <
      #((honest ∩ R.namedBundle s).filter fun j => D.head j p.name ∧ ∀ i ∈ R.owed s, D.part j p.name i)) ∧
    (R.Bound → p.kind = .bound → ∀ j ∈ honest ∩ R.readers, D.part j p.name j ∨ j ∈ R.owed s)

/-- With at most f members that are not honest and true receipts, each sender that stands, in the running round or in
a closed one, has its holders, and each post that counts is available, whatever the blocks hold. -/
def Holders : Prop :=
  ∀ (N w E : ℕ) (B : Blocks N) (honest : Finset (Fin N)) (D : Data N),
    0 < N → #honestᶜ ≤ faults N → Truthful (quorum N) w B E honest D →
    (∀ s ∈ (run (quorum N) w B E).now.standing (quorum N), Stands (run (quorum N) w B E).now honest D s) ∧
    ∀ c ∈ (run (quorum N) w B E).closed, (∀ s ∈ c.data.standing (quorum N), Stands c.data honest D s) ∧
      ∀ s ∈ c.data.counted (quorum N), Available c.data honest D s

/-! ## Honest posts count, on a timely chain -/

/-- The receipt of an honest reader keeps to the rules and names all data of honest senders. This is what the premise
on streams gives. -/
def Fair (honest : Finset (Fin N)) (b : Board N) : Entry N → Prop
  | .heads r j H P => j ∈ honest → r = b.round → b.stage = .heads →
      H ⊆ b.now.senders ∧ P ⊆ H ∩ b.now.boundSenders ∧ honest ∩ b.now.senders ⊆ H ∧
        (b.now.Bound → honest ∩ b.now.boundSenders ⊆ P)
  | .bundles r j S => j ∈ honest → r = b.round → b.stage = .bundles → S ⊆ b.now.shown ∧ honest ∩ b.now.shown ⊆ S
  | _ => True

/-- The entry is of the kind that member j sends in this round and stage. -/
def Due (round : ℕ) (stage : Stage) (j : Fin N) : Entry N → Prop
  | .post r s _ => stage = .posts ∧ r = round ∧ s = j
  | .heads r s _ _ => stage = .heads ∧ r = round ∧ s = j
  | .shows r s _ => stage = .shows ∧ r = round ∧ s = j
  | .bundles r s _ => stage = .bundles ∧ r = round ∧ s = j

/-- The rounds in which honest members post are live. A round in which they wait for a root is not. Up to height E, in
live rounds, receipts of honest readers are fair, and if a stage still runs at its deadline, each honest member that
has to act in it has its entry in one of the w blocks of the stage. -/
def Timely (q w : ℕ) (B : Blocks N) (E : ℕ) (honest : Finset (Fin N)) (live : ℕ → Bool) : Prop :=
  ∀ h < E, live (before q w B h).round → (∀ e ∈ B.entries (h + 1), Fair honest (before q w B h) e) ∧
    ((before q w B h).since + w = h + 1 → ∀ j ∈ honest,
      ((before q w B h).stage = .shows → j ∈ (before q w B h).now.owing q) →
      ∃ k < w, ∃ e ∈ B.entries (h + 1 - k), Due (before q w B h).round (before q w B h).stage j e)

/-- What a closed round gives honest members: their posts count, none owes another a part, their receipts came in
before the close if the round has parts, and the round took two windows at most, or four if it was bound. -/
def Served (q w : ℕ) (honest : Finset (Fin N)) (c : Closed N) : Prop :=
  honest ⊆ c.data.counted q ∧ (∀ s ∈ honest, Disjoint (c.data.owed s) honest) ∧
  (c.data.HasParts → honest ⊆ c.data.readers) ∧ c.height ≤ c.start + (if c.data.Bound then 4 else 2) * w

/-- On a timely chain each live round that closes serves the honest members, they stay participants, before and after
roots, and no stage of a live round outlasts its deadline. -/
def Counts : Prop :=
  ∀ (N w E : ℕ) (B : Blocks N) (honest : Finset (Fin N)) (live : ℕ → Bool),
    0 < w → #honestᶜ ≤ faults N → live 1 → Timely (quorum N) w B E honest live →
    (∀ c ∈ (run (quorum N) w B E).closed, live c.round → Served (quorum N) w honest c) ∧
    honest ⊆ (run (quorum N) w B E).now.participants ∧
    (live (run (quorum N) w B E).round → E < (run (quorum N) w B E).since + w)

/-- On a timely chain with true receipts, take any post that counts in a live round, a cheater's too. More than f honest
signers of receipts hold its head, and if it is a bound post of a bound round, each honest member holds its part, or is
owed it and more than f honest signers of receipts for the bundle hold it. -/
def Supplied : Prop :=
  ∀ (N w E : ℕ) (B : Blocks N) (honest : Finset (Fin N)) (live : ℕ → Bool) (D : Data N),
    0 < N → 0 < w → #honestᶜ ≤ faults N → live 1 → Truthful (quorum N) w B E honest D →
    Timely (quorum N) w B E honest live →
    ∀ c ∈ (run (quorum N) w B E).closed, live c.round → ∀ s ∈ c.data.counted (quorum N), ∃ p ∈ c.data.posts s,
      faults N < #((honest ∩ c.data.named s).filter fun i => D.head i p.name) ∧
      (c.data.Bound → p.kind = .bound → ∀ j ∈ honest, D.part j p.name j ∨
        j ∈ c.data.owed s ∧ faults N < #((honest ∩ c.data.namedBundle s).filter fun i => D.part i p.name j))

/-- The bound rounds among the k rounds from r, with the running one. -/
def Board.boundIn (b : Board N) (r k : ℕ) : ℕ :=
  (b.closed.countP fun c => r ≤ c.round ∧ c.round < r + k ∧ c.data.Bound) +
    if r ≤ b.round ∧ b.round < r + k ∧ b.now.Bound then 1 else 0

/-- On a timely chain, let round r run at height g, let the k rounds from r be live with at most c of them bound, and
let no root overtake them. Then all of them have closed 2 (k + c) windows after g. The specification has k ≤ 9 and
c = 1 for the table, from the opening block, and k ≤ 9 and c ≤ 2 for a batch of keys, from the root or the close that
opens it, which gives 20 and 22 windows at most. -/
def Windows : Prop :=
  ∀ (N w E g k c : ℕ) (B : Blocks N) (honest : Finset (Fin N)) (live : ℕ → Bool),
    0 < w → #honestᶜ ≤ faults N → live 1 → Timely (quorum N) w B E honest live →
    let r := (run (quorum N) w B g).round
    (∀ x, r ≤ x → x < r + k → live x) →
    (∀ h, g ≤ h → h < E → B.roots (h + 1) ≠ 0 → r + k ≤ (run (quorum N) w B h).round) →
    (run (quorum N) w B E).boundIn r k ≤ c → g + 2 * (k + c) * w ≤ E →
    ∀ x, r ≤ x → x < r + k → ∃ d ∈ (run (quorum N) w B E).closed, d.round = x

end Consensus.Receipts
