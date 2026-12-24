import Refine.Chain.Statement
/-!
# The model's game, played with the code

In the model's game a call passes if it meets the rule Allowed. Here the adversary also starts nodes, each a light
client of the code that holds a term, and calls the code on them. The code says whether a node takes a header, enters
the next term or passes evidence, whether a voter's lists and block pass their tests, and which bytes an honest key
signs. What passes is carried out and written to the log as the model's call for it, with no test of Allowed. The
crate has no voter, so judge joins its functions as a voter would. The duties that lie outside the crate stay as the
model has them: a key is live and listed, a node starts on an accepted header, views follow Simplex's rule, a block
meets the application's test, and an attested block was accepted. As in the model, a header counts as accepted once
any party of the run has accepted it, and judge reads this in the log. Key generation and signing are the suite's.

Carried says that this is the model's game against the adversary lifted G A and that no call of the code fails. So each
claim on the model's log holds of the log that the code writes. This binds what the code lets pass and the bytes of
votes. VotesPass adds that each vote that the model allows on lists of exactly a quorum passes. What a node must take, how heights move and the
bodies of kinds above 3 are bound by Claim alone.
-/

noncomputable section
namespace Refine.Chain

open Aeneas Aeneas.Std Classical Common chain_core Finset
open _root_.Consensus (Term Cert Subject Proposal Setting Log Call Grounds Adversary Allowed Accepted Did Live Holds Rule
  Origin Forked Framed Trusted FinalUnder Keyed Closed chance quorum epochOf store forger finder)

/-- What a vote key signs besides votes and attestations. -/
inductive Use
  | item (height : Std.U64) (digest : Slice Std.U8) | post (key : Slice Std.U8)
  | change (digest : Array Std.U8 48#usize) | ready (digest : Array Std.U8 48#usize)
def Use.body : Use → Result (alloc.vec.Vec Std.U8)
  | .item h d => vote.item h d
  | .post key => vote.post key
  | .change d => vote.change d
  | .ready d => vote.ready d

/-- A call of the adversary. Nodes are numbered from 0 in the order of their start. -/
inductive Drive
  /-- A call of the model, which passes by the model's rule. -/
  | model (c : Call)
  /-- A node starts on the launched genesis or on an accepted header, with the bytes of the committee that it names. -/
  | start (L : Std.U64) (h : header.Header) (input : Slice Std.U8)
  /-- Node k accepts h on a list and keeps its state, as a full node does. -/
  | finalized (k : ℕ) (h : header.Header) (v u : Std.U64) (l : Slice Std.U8)
  | attested (k : ℕ) (h : header.Header) (count : Std.Usize) (l : Slice Std.U8)
  /-- Node k climbs to h, or enters the term that h seats. -/
  | step (k : ℕ) (h : header.Header) (v u : Std.U64) (l : Slice Std.U8)
  | stepAttested (k : ℕ) (h : header.Header) (count : Std.Usize) (l : Slice Std.U8)
  | turn (k : ℕ) (h : header.Header) (l input : Slice Std.U8)
  /-- Node k tests evidence against member j of its term. -/
  | accuse (k : ℕ) (j : Std.Usize) (s : vote.Subject) (sig : Slice Std.U8) (s' : vote.Subject) (sig' : Slice Std.U8)
  /-- Key i votes as member j of node k's term, with a block, its parent and lists of votes at hand. L is the length
  of an epoch. -/
  | vote (i k : ℕ) (j : Std.Usize) (L : Std.U64) (s : vote.Subject) (block parent : header.Header)
      (lists : List (vote.Subject × Slice Std.U8))
  /-- Key i attests, as member j of node k's term, a block that was accepted in it or that names another domain. -/
  | attest (i k : ℕ) (j : Std.Usize) (block : header.Header)
  /-- Key i signs an item, a post, a change or a mark, under any domain and index. -/
  | use (i : ℕ) (domain : Array Std.U8 48#usize) (j : Std.Usize) (u : Use)
abbrev Driver := Prog Drive (fun _ => Option Bytes) Unit

/-- No payload comes within 90 bytes of usize::MAX. A call with such a payload is refused. -/
def Drive.Small : Drive → Prop
  | .accuse _ _ s _ s' _ => payloadLength s + 90 ≤ Usize.max ∧ payloadLength s' + 90 ≤ Usize.max
  | .vote _ _ _ _ s _ _ lists => payloadLength s + 90 ≤ Usize.max ∧ ∀ x ∈ lists, payloadLength x.1 + 90 ≤ Usize.max
  | .use _ _ _ (.item _ d) | .use _ _ _ (.post d) => d.val.length + 90 ≤ Usize.max
  | _ => True

/-- Each node, with the term that it holds: the header on which it started or last turned, and its committee. -/
abbrev Nodes := List (client.Client × Term)
/-- What is carried out: the entry for the log and, for a vote, the key that signs and the message that the code made.
Other entries hold their own message. -/
structure Move where
  entry : Call
  signs : Option (ℕ × Bytes) := none
/-- The value that a call of the code returns, if it returns. -/
def got {α : Type} (r : Result α) : Option α := if h : ∃ x, r = .ok x then some h.choose else none
/-- The list of count signatures that the bytes l hold in the term T, if they hold one. It is unique (Encoding), and
list::signers and list::signature read it (Lists). -/
def certOf (T : Term) (count : ℕ) (l : Slice Std.U8) : Cert :=
  if h : ∃ c, Listed T.size count (Rust.bytes l.val) c then h.choose else []

/-- A call on node k. Nothing happens if there is no such node. -/
def Nodes.at (ns : Nodes) (k : ℕ) (f : client.Client → Term → Result (Option Move × Nodes)) :=
  match ns[k]? with
  | some a => f a.1 a.2
  | none => .ok (none, ns)

variable (G : Setting) [Ext]

/-- The code's check of each list that a voter has at hand, at the quorum of its term. -/
def checked (K : committee.Committee) (d : Array Std.U8 48#usize) : List (vote.Subject × Slice Std.U8) → Result Bool
  | [] => .ok true
  | x :: rest => do
    let n ← K.size
    let q ← committee.quorum n
    let body ← vote.body x.1
    let good ← list.check K d body.deref q x.2
    let more ← checked K d rest
    .ok (good && more)

/-- The model's Rule, where the code gives two parts: fits tests the proposal against the block and the block against
its parent, and parent is the digest of the block's parent. The test Origin, on the first parent of an epoch, stays the
model's. -/
def Views (log : Log) (T : Term) (g : Grounds) (fits : Proposal → Prop) (parent : Bytes) : Subject → Prop
  | .notarize p =>
    let seen := g.lists.map (·.1)
    fits p ∧ p.parent < p.view ∧ (∀ w, p.parent < w → w < p.view → .nullify p.epoch w ∈ seen) ∧
    if p.parent = 0 then Origin G log T p.epoch g.parent else ∃ u,
      let r := ⟨p.epoch, p.parent, u, parent⟩; .notarize r ∈ seen ∨ .finalize r ∈ seen
  | s => Rule G log T g s

/-- What the code decides on a call: the move to carry out, if any, and the nodes afterwards. -/
def judge (log : Log) (ns : Nodes) (x : Drive) : Result (Option Move × Nodes) :=
  let when (p : Prop) (m : Move) := if p then some m else none
  let final (T : Term) (h : header.Header) (v u : Std.U64) (l : Slice Std.U8) : Move :=
    { entry := .accept T (toHeader h)
        (.finalized (.ofNat _ (epochOf G.length h.height.val)) (num v) (num u) (certOf T (quorum T.size) l)) }
  let told (T : Term) (h : header.Header) (count : ℕ) (l : Slice Std.U8) : Move :=
    { entry := .accept T (toHeader h) (.attested (certOf T count l)) }
  match x with
  | .model c => .ok (when (Allowed G log c) { entry := c }, ns)
  | .start L h input => do
    let r ← client.Client.start L h input
    let seated := L.val = G.length ∧ (Did log (.launch (toHeader h)) ∨ ∃ T, Accepted log T (toHeader h))
    .ok (none, ns ++ (if seated then r else none).toList.map fun c => (c, ⟨toHeader h, toCommittee c.committee⟩))
  | .finalized k h v u l => ns.at k fun c T => do
    let b ← c.finalized h v u l
    .ok (when b (final T h v u l), ns)
  | .attested k h count l => ns.at k fun c T => do
    let b ← c.attested h count l
    .ok (when b (told T h count.val l), ns)
  | .step k h v u l => ns.at k fun c T => do
    let r ← c.step h v u l
    .ok (when r.1 (final T h v u l), ns.set k (r.2, T))
  | .stepAttested k h count l => ns.at k fun c T => do
    let r ← c.step_attested h count l
    .ok (when r.1 (told T h count.val l), ns.set k (r.2, T))
  | .turn k h l input => ns.at k fun c T => do
    let r ← c.turn h l input
    .ok (when r.1 (told T h (quorum T.size) l),
      ns.set k (r.2, if r.1 then ⟨toHeader h, toCommittee r.2.committee⟩ else T))
  | .accuse k j s sig s' sig' => ns.at k fun c T => do
    let K ← client.Client.impl.committee c
    let d ← client.Client.impl.domain c
    let b ← evidence.check K d j s sig s' sig'
    .ok (when b { entry := .accuse T j.val (toSubject s) (Rust.bytes sig.val) (toSubject s') (Rust.bytes sig'.val) },
      ns)
  | .vote i k j L s block parent lists => ns.at k fun c T => if L.val ≠ G.length then .ok (none, ns) else do
    let K ← client.Client.impl.committee c
    let d ← client.Client.impl.domain c
    let good ← checked K d lists
    let x ← block.digest
    let y ← parent.digest
    let e ← header.epoch L block.height
    let link ← header.follows L parent block
    let last ← header.is_last L block.height
    let body ← vote.body s
    let m ← vote.message d j body.deref
    let g : Grounds :=
      ⟨toHeader block, toHeader parent, lists.map fun l => (toSubject l.1, certOf T (quorum T.size) l.2)⟩
    let fits : Proposal → Prop := fun p => p.payload = (dig x).1 ∧ e.val = p.epoch ∧
      (link ∧ G.valid g.parent g.block ∨ block = parent ∧ last)
    .ok (when (Live log i ∧ Holds log T j.val i ∧ good ∧ Views G log T g fits (dig y).1 (toSubject s))
      ⟨.vote i T j.val (toSubject s) g, some (i, 0 :: 0 :: Rust.bytes m.val)⟩, ns)
  | .attest i k j block => ns.at k fun c T => do
    let d ← client.Client.impl.domain c
    let x ← block.digest
    let body ← vote.attestation block.height x.to_slice
    let m ← vote.message d j body.deref
    .ok (when (Live log i ∧ Holds log T j.val i ∧ (Accepted log T (toHeader block) ∨ block.domain ≠ d))
      ⟨.vote i T j.val (.attest (num block.height) (dig x).1) ⟨toHeader block, toHeader block, []⟩,
        some (i, 0 :: 0 :: Rust.bytes m.val)⟩, ns)
  | .use i d j u => do
    let body ← u.body
    let m ← vote.message d j body.deref
    .ok (when (Live log i) { entry := .other i (0 :: 0 :: Rust.bytes m.val) }, ns)

/-- The honest parties carry out what judge passes. They keep the nodes, the log, and whether a call of the code failed.
The two bytes before a message are those of FIPS 204 under the empty context string. As in the model, the store is
shown the signatures that were checked, which changes nothing in the game. -/
def host (x : Drive) (s : Nodes × Log × Bool) : Keyed (Option Bytes × Nodes × Log × Bool) :=
  if x.Small then
    match got (judge G s.2.1 s.1 x) with
    | some (some m, ns) => do
      (m.entry.shows G).forM fun k => (fun _ => ()) <$> call k
      let r ← match m.signs with
        | some (i, msg) => call (.sign i msg)
        | none => m.entry.act G
      pure (r, ns, (m.entry, r) :: s.2.1, s.2.2)
    | some (none, ns) => pure (none, ns, s.2)
    | none => pure (none, s.1, s.2.1, true)
  else pure (none, s)
/-- The game played with the code, with at most n honest keys. It returns the log, and whether a call failed. -/
def playCode (n : ℕ) (A : Driver) : Closed (Log × Bool) :=
  (·.1.2.2) <$> (A.serve (host G) ([], [], false)).serve (store G.toSuite n) ([], [])

/-- The adversary of the model runs judge itself on a copy of the log, and hands on each move as a call. All tests in
judge are on public values: runs of the code, hashes, checks of signatures, the test valid, and searches in the call
and the log. -/
def relay (x : Drive) (s : Nodes × Log) : Prog Call (fun _ => Option Bytes) (Option Bytes × Nodes × Log) :=
  if x.Small then
    match got (judge G s.2 s.1 x) with
    | some (some m, ns) => (fun r => (r, ns, (m.entry, r) :: s.2)) <$> call m.entry
    | some (none, ns) => pure (none, ns, s.2)
    | none => pure (none, s)
  else pure (none, s)
/-- The lifted adversary runs A once. The choices in got and certOf pick the only value that fits, which running the
code or reading the list finds. -/
def lifted (A : Driver) : Adversary := Prod.fst <$> A.serve (relay G) ([], [])

/-- The game played with the code is the model's game against the lifted adversary, and no call of the code fails. -/
def Same (n : ℕ) (A : Driver) : Prop := playCode G n A = (·, false) <$> _root_.Consensus.play G n (lifted G A)
/-- If A makes at most m calls, so does the lifted adversary. -/
def OneCall (A : Driver) : Prop := ∀ m, A.Calls (fun _ => true) m → (lifted G A).Calls (fun _ => true) m
/-- In the game played with the code, two events each need a forgery under one of the n honest keys or a collision of
the hash. The first is a failed call, a fork among trusted headers, or evidence on conflicting votes against an innocent
member. The second is a trusted header other than genesis that lies under no finalized header. -/
def Bounded (n : ℕ) (A : Driver) : Prop :=
  let bound := ∑ i ∈ range n, G.toSuite.euf (forger G.toSuite n i (_root_.Consensus.run G (lifted G A))) +
    G.toSuite.coll (finder G n (lifted G A))
  chance ((fun r => r.2 = true ∨ Forked G r.1 ∨ Framed r.1) <$> playCode G n A) ≤ bound ∧
    chance ((fun r => ∃ h, Trusted r.1 h ∧ ¬ FinalUnder G r.1 h) <$> playCode G n A) ≤ bound

end Refine.Chain
end

namespace Refine.Chain
open Aeneas Aeneas.Std Aeneas.Std.WP Classical Common chain_core Finset
open _root_.Consensus (Suite Term Setting Allowed Conflict faults quorum)

/-- **The model's game, its safety and its finality, carried to the code**, for all hashes and checks of signatures
that agree with the suite. -/
def Carried : Prop := ∀ (G : Setting) [Ext], Agrees G.toSuite → 2 ≤ G.length →
  ∀ n A, Same G n A ∧ OneCall G A ∧ Bounded G n A
/-- **The same with the translated cSHAKE256 and ML-DSA-65 Verify**, for the suite of Real. -/
def CarriedReal : Prop := ∀ (rnd : PMF Bytes) (G : Setting), G.toSuite = screened rnd →
  2 ≤ G.length → ∀ n A, @Same G realExt n A ∧ @OneCall G realExt A ∧ @Bounded G realExt n A

/-- **Votes pass.** At a node that holds its term, a vote that the model allows passes, if each list at hand is the
encoding of exactly a quorum of signatures. -/
def VotesPass : Prop := ∀ (G : Setting) [Ext], Agrees G.toSuite →
  ∀ log (ns : Nodes) i k j L s block parent lists c T top, ns[k]? = some (c, T) → InTerm G.toSuite c G.length T top → L.val = G.length →
  (Drive.vote i k j L s block parent lists).Small →
  (∀ l ∈ lists, ∃ cert, Listed T.size (quorum T.size) (Rust.bytes l.2.val) cert) →
  Allowed G log (.vote i T j.val (toSubject s)
    ⟨toHeader block, toHeader parent, lists.map fun l => (toSubject l.1, certOf T (quorum T.size) l.2)⟩) →
  judge G log ns (.vote i k j L s block parent lists) ⦃ r => r.1.isSome ⦄

/-- **Accountability, carried to the code.** If the code passes two lists of a quorum on conflicting votes in a term,
it passes evidence against N - 2f members, each with the signatures that it reads at the member's places in the two
lists. -/
def Accounts : Prop := ∀ (S : Suite) [Ext], Agrees S → ∀ (K : committee.Committee) (T : Term) d (s s' : vote.Subject)
    (body body' : alloc.vec.Vec Std.U8) (l l' : Slice Std.U8) (n q : Std.Usize),
  Formed K.members.val → toCommittee K = T.seats → dig d = T.domain S →
  payloadLength s + 90 ≤ Usize.max → payloadLength s' + 90 ≤ Usize.max →
  (∃ e, Conflict e (toSubject s) (toSubject s')) → K.size = .ok n → committee.quorum n = .ok q →
  vote.body s = .ok body → vote.body s' = .ok body' →
  list.check K d body.deref q l = .ok true → list.check K d body'.deref q l' = .ok true →
  ∃ who who', list.signers n q l = .ok (some who) ∧ list.signers n q l' = .ok (some who') ∧
    n.val - 2 * faults n.val ≤ #{i ∈ range n.val | ∃ (j p p' : Std.Usize) (sig sig' : Slice Std.U8), j.val = i ∧
      who.val[p.val]? = some j ∧ who'.val[p'.val]? = some j ∧ list.signature n l p = .ok sig ∧
      list.signature n l' p' = .ok sig' ∧ evidence.check K d j s sig s' sig' = .ok true}

end Refine.Chain
