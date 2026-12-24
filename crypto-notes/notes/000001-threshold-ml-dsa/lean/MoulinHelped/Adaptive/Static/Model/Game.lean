-- Counterpart under static corruption: `MoulinHelped.Model.Game`.
import Moulin.Model.IdealSigner
import MoulinHelped.Adaptive.Static.Model.Fast
import MoulinHelped.Adaptive.Static.Model.PackedParty
/-! # The security game over ideal channels

This file is the static model at a given set of corrupt parties (the class Bad). It claims nothing on falls.

The adversary controls the coordinator and the corrupt parties. Each step reads the corrupt set as a parameter. The game of this file
keeps one set, and the game of `Adaptive/Model/Game` runs the same steps at the parties fallen so far, with its own rule for the pads of
four rounds. The adversary starts runs at honest parties, and moves each run on by giving it a reply, or by telling it to abort and
disclose. A batch that is ready forms the deposit, and the adversary picks six or four rounds for each online phase. H, ExpandA and the
hash that gives the tie weights are random oracles.

What is ideal.
- The nonce of an honest run is its number, and a run ends if its first reply lists the number of a run that has not started, which stands for nonces that
  cannot be guessed. A session identifier is the task with the nonces and 64 bytes that the coordinator names. A
transcript is the task with the list of broadcast parts, so transcript hashes do not collide.
- An authentication tag of a message is an entry in a log. The coordinator may spoil any such tag, and those of corrupt parties pass unless
it does. The tags on stored shares and the MACs of four rounds are not ideal: they are values that the parties compute.
- The streams of pairs of honest parties are uniform, and are drawn for each session at their first use. The coordinator names the streams
that a party shares with corrupt parties. Where pairwise keys are being set up it may also name them for an honest pair, which stands for
unequal keys, and the echo after the deal then fails at both ends.
- The pads of a round of four come from a fresh table for each transcript, and the coordinator names the rest of each pad, which stands
for the pairs with corrupt signers.
- Dithers and wide masks are drawn from their distributions. A disclosure shows streams and dithers.
- Pairwise keys, hashes of seeds and of run keys, and ciphertexts are absent, so nothing binds a stream, a dither or a pad. The simulator
for falls rewrites them after their use. On bytes this needs programmed oracles and a term for ML-KEM.

What restricts the adversary. Holders of one key hold equal pairwise keys. Committees are static, and each has at most f corrupt members.
The game of this file keeps its caps by refusing a call, and the game with falls reads most of them at the end. Runs count at each honest
party. Key generations, batches and resharings count at the least honest holder, and attempts at the least honest signer.

What gives the adversary more than the protocol does. Honest parties accept each task and message. A failed session leaves its batch
usable, and a refused request changes nothing. The adversary reads the log of tags, and by the move peek it learns which step a phase of
four rounds would send next.

What is left out: restarts, copies of a party, bytes, certificates and running time. `Adaptive/OnBytes` has a game on bytes with falls. Each
session draws streams for all pairs of parties of the game, and the light simulator of the static family is not copied. -/
open MoulinMajority MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
universe u
variable {G : Setup} {α β H O Q : Type} {R : Q → Type} {m : Type → Type u}

/-- A transcript: the task with the broadcast parts of all replies, newest first. -/
structure Transcript (G : Setup) where (task : Task G) (past : List (Broadcast G))
/-- The broadcast part of reply number n, counted from 1. -/
def Transcript.reply (d : Transcript G) (n : ℕ) : Broadcast G := d.past.reverse.getD (n - 1) {}
/-- The transcript after the commit point. That of a packed batch takes the form of a plain batch among the holders. -/
def Transcript.afterCommit (d : Transcript G) : Transcript G := if d.task.slots = 0 then d else let l := d.past.reverse
  ⟨d.task.afterCommit, (l.take 3 ++ d.reply 7 :: l.drop 5).reverse⟩
/-- A session identifier: the task, the nonces of its parties, and the bytes that stand for them at the random oracle. -/
abbrev SessionId (G : Setup) := Task G × (Party G → Option (ℕ ⊕ ℕ)) × Dig
/-- The session identifier, read from the first reply. -/
def Transcript.sid (d : Transcript G) : Option (SessionId G) :=
  d.past.getLast?.map fun r => (d.task, fun j => if j ∈ d.task.parties ∪ d.task.receivers then some (r.nonces j) else none, r.sid)
/-- The tags of one party on one transcript, with its entry for each other party. -/
abbrev Tag (G : Setup) := Party G × Transcript G × (Party G → Vals)
/-- The part of a reply that one party gets. named gives, with the first reply, the streams that the coordinator knows.
received gives the entries of the deals or of a batched opening, or the sums and points of a packed batch. spoiled
lists the parties whose tags fail. -/
structure Private (G : Setup) where (named : Party G → Option (PairStreams × PairStreams)) (received : Bool → Party G → Vals) (spoiled : Finset (Party G))
/-- A run at an honest party: its transcript, what it holds, its messages so far (newest first), the steps that wait for a
reply, and the result of its steps. -/
structure Run (G : Setup) (H O Q : Type) (R : Q → Type) (β : Type) where
  (party : Party G) (transcript : Transcript G) (own : H) (log : List (Outgoing G O × Message G))
  (wait : Option (Broadcast G → (Party G → Vals) → PartySteps G O Q R β)) (result : Option β)
/-- j is the least honest holder. -/
def Task.IsLeader (t : Task G) (j : Party G) : Prop := (t.holders \ G.corrupt).min = some j
/-- j is the least honest signer. -/
def Task.IsSpender (t : Task G) (j : Party G) : Prop := (t.signers \ G.corrupt).min = some j
/-- What the coordinator gets from a party: nothing, a message, a complaint about a failed tag, or a disclosure of streams
and dithers. -/
inductive Response (G : Setup) | quiet | sent (b : Message G) | complaint (j : Party G) | disclosed (keys : Party G → PairStreams × PairStreams) (dith : ℕ → Pair)
variable (a : Run G H O Q R β)
/-- The run sends the message b, and tags it if it is a sender of the echo. -/
def Run.send (s : Outgoing G O) (b : Message G) (k : Broadcast G → (Party G → Vals) → PartySteps G O Q R β) (tags : List (Tag G)) :
    Run G H O Q R β × List (Tag G) :=
  ({ a with wait := some k, log := (s, b) :: a.log }, if a.party ∈ s.echo then (a.party, a.transcript, b.entry) :: tags else tags)
/-- The tests on a reply: the party's own entry must be listed unchanged, and all tags must pass, where apart holds of
parties whose keys differ from this party's. It gives the steps that follow, or what the party says as it ends. -/
def Run.take (tags : List (Tag G)) (apart : Party G → Prop) (r : Broadcast G) (p : Private G) : Option (Response G ⊕ PartySteps G O Q R β) := do
  let k ← a.wait; let (s, b) ← a.log.head?
  let l := if s.spread then p.received false else r.list
  let fails (j : Party G) := j ∈ p.spoiled ∨ j ∉ G.corrupt ∧ (apart j ∨ ∀ τ ∈ tags, ¬ (τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = l j))
  pure <| if s.lists ∧ l a.party ≠ b.entry a.party then .inl .quiet else
    ((s.echo.erase a.party).filter fails).min.elim (.inr (k r l)) (.inl <| .complaint ·)

/-- A run after the commit point holds the number of its session and its points. A batch that is ready ends with its
attempts. -/
abbrev OnlineRun (G : Setup) := Run G (ℕ × OutputShares) OutputShares Ask Ask.Ans (Option ReadyBatch)
/-- The state of the fast phase: waiting steps, pads by transcript, and each padded message. The simulator alone writes
notes, drawn and extra. -/
structure FastState (G : Setup) where
  (waits : List (ℕ × (Broadcast G → (Party G → Vals) → PostCommit G Unit)) := []) (pads : List (Transcript G × (Party G → Vals)) := [])
  (marks : List ((Party G × Transcript G) × Vals) := []) (notes : List (Transcript G × Vals) := []) (drawn : List ((ℕ × ℕ) × Vals) := [])
  (extra : ℕ → OutputShares := 0)
/-- The state after the commit point: runs, tags, stored shares, reported keys, signing sessions (key number, first
transcript, message and μ), the number of attempts spent and the state of the fast phase. -/
structure State (G : Setup) where
  (runs : List (OnlineRun G)) (tags : List (Tag G)) (stored : List (Party G × KeyInfo × Vals)) (reports : List (Party G × KeyInfo))
  (sessions : List (ℕ × Transcript G × Bytes × Bytes)) (attemptsSpent : ℕ) (fast : FastState G := {})
/-- What differs between the game and the simulator: how oracle code runs, a party's wide masks, what happens before a
run sends a step, and how a message of the fast phase is formed. -/
structure Hooks (G : Setup) (m : Type → Type u) where
  (lift : {β : Type} → X β → m β) (wideMask : Bool → m Vals) (before : OnlineRun G → Step → State G → m (State G))
  (pad : OnlineRun G → Outgoing G OutputShares → Vals → State G → m (Vals × State G))
/-- A call of H. -/
def hash (y : Bytes) : X Out := call (Ora.h y)
/-- The public key of a stored share under the matrix A. -/
def KeyInfo.pk (key : KeyInfo) (A : Mat) : PK := ⟨key.rho, A, high key.t⟩
/-- The services that steps ask of the game. -/
def State.serve (s : State G) (a : OnlineRun G) : (x : Ask) → X (x.Ans × State G)
  | .matrix rho => (·, s) <$> call (Ora.a rho)
  | .weights sid ω => (·, s) <$> call (Ora.tie sid ω)
  | .spend key A msg => (fun mu => (mu, { s with sessions := (key.keyNo, a.transcript, msg, mu) :: s.sessions })) <$> digest hash (key.pk A) msg
  | .offsets r A mu wt => (fun v => (fun τ => if h : τ < 32 then v ⟨τ, h⟩ else none, s)) <$>
      each 32 fun τ => (wt τ).elim (pure none) (pickOffset r hash A mu)
  | .store key share => pure ((), { s with stored := (a.party, key, share a.own.2) :: s.stored })
  | .report key => pure ((), { s with reports := (a.party, key) :: s.reports })
/-- A batch that becomes ready keeps its share of the deposit. -/
def OnlineRun.ready (a : OnlineRun G) (b : Option ReadyBatch) : OnlineRun G :=
  { a with result := b, own := (a.own.1, b.elim a.own.2 fun p => update a.own.2 .part (depositShare a.transcript.task a.party p a.own.2)) }
/-- A helper sends that share to the coordinator. -/
def OnlineRun.deposit (a : OnlineRun G) (b : Option ReadyBatch) : Response G :=
  if b.isSome ∧ a.party ∉ a.transcript.task.signers then .sent { sum := (a.ready b).own.2 .part } else .quiet
variable [Monad m] (η : Hooks G m)
/-- Run number c goes on with the steps p until it sends or ends. -/
def State.settle (c : ℕ) : PostCommit G (Option ReadyBatch) → State G → m (Response G × State G)
  | .ask x k, s => s.runs[c]?.elim (pure (.quiet, s)) fun a => do let (y, s) ← η.lift (s.serve a x); settle c (k y) s
  | .send f k, s => s.runs[c]?.elim (pure (.quiet, s)) fun a => do
    let s ← η.before a f.step s; let a := s.runs[c]?.getD a; let b := f.body a.own.2; let y := a.send f b k s.tags
    pure (.sent b, { s with runs := s.runs.set c y.1, tags := y.2 })
  | .done b, s => pure (s.runs[c]?.elim .quiet (·.deposit b), { s with runs := s.runs.modify c (·.ready b) })
  | .fail, s => pure (.quiet, s)
/-- The fast session with run number c goes on with the steps p, where x is the pad that the coordinator names. -/
def State.fastSettle (c : ℕ) (x : Vals) : PostCommit G Unit → State G → m (Response G × State G)
  | .ask z k, s => s.runs[c]?.elim (pure (.quiet, s)) fun a => do let (y, s) ← η.lift (s.serve a z); fastSettle c x (k y) s
  | .send f k, s => s.runs[c]?.elim (pure (.quiet, s)) fun a => (fun (v, s) => (.sent { sum := v }, { s with
      runs := s.runs.set c { a with log := (f, { sum := v }) :: a.log }, fast.waits := (c, k) :: s.fast.waits })) <$> η.pad a f x s
  | _, s => pure (.quiet, s)
/-- The step that a fast session would send next. The state does not change. -/
def State.peek (a : OnlineRun G) (s : State G) : PostCommit G Unit → m Step
  | .ask z k => do State.peek a s (k (← η.lift (s.serve a z)).1)
  | .send f _ => pure f.step
  | _ => pure .other
/-- The stored share that party j holds for the task t. -/
def State.share (s : State G) (t : Task G) (j : Party G) : Option Vals := match t with
  | .batch _ key _ | .reshare _ key _ => if j ∈ t.parties then (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) else some 0
  | _ => some 0
/-- What a party takes past its commit point: its transcript, the numbers of its session and of the key that it makes, and
the outputs. -/
structure Entry (G : Setup) where (party : Party G) (transcript : Transcript G) (runNo keyNo : ℕ) (revealed : ℕ → Option (ℕ → Moulin.Fp)) (out : OutputShares)
/-- Starts the steps after the commit point. Only here does a run read a stored share. -/
def State.enter (e : Entry G) (s : State G) : m (Response G × State G) := do
  let t := e.transcript.task; let j := e.party
  let (own, p) : OutputShares × PostCommit G (Option ReadyBatch) ← match t with
    | .keygen _ => (fun w => (e.out + Pi.single .wideMask w, (fun _ => none) <$> keygenFinish t j (e.transcript.reply 1).sid e.runNo e.keyNo)) <$> η.wideMask (t.IsLeader j)
    | .batch _ key _ => pure (update e.out .key (cut (2944, 1280) ((s.share t j).getD 0)), some <$> openMaskedKey t j key (e.transcript.reply 4).word e.revealed)
    | .reshare S key ρ => pure (fun x => match x, decide (j ∈ S) with
        | .key, true => (s.share t j).getD 0 | .pad, true => cut (5912, 2608) (e.out .pad - e.out .part)
        | .keyMask, false => cut (5912, 2608) (e.out .keyMask) | .tagTest, false => skip (5912, 2608) (e.out .keyMask) | .pad, false => e.out .pad | _, _ => 0,
      (fun _ => none) <$> resharing t j key ρ e.runNo)
  State.settle η s.runs.length p { s with runs := s.runs ++ [⟨j, e.transcript, (e.runNo, own), [], none, none⟩] }
/-- The adversary's moves after the commit point: call an oracle, give run c a reply, open a signing session of either
kind on attempts ts of a ready batch for a message, give a fast session a reply or ask which step it would send on
one, or look at tags, last steps and public keys. -/
inductive OnlineMove (G : Setup)
  | ora (z : Ora) | next (c : ℕ) (r : Broadcast G) (p : Private G) | sign (c : ℕ) (ts : List ℕ) (msg : Bytes) | look
  | fastSign (c : ℕ) (ts : List ℕ) (msg : Bytes) (x : Vals) | fastNext (c : ℕ) (r : Broadcast G) (x : Vals)
  | peek (c : ℕ) (r : Broadcast G)
/-- An oracle's answer, the logs, or what the party says. -/
abbrev OnlineMove.Reply : OnlineMove G → Type | ora z => z.Ans | peek .. => Step | look => List (Tag G) × List Step × List (Party G × KeyInfo) | _ => Response G
/-- The game's answers to these moves. At each party an attempt serves one session at most. -/
def State.answer : (x : OnlineMove G) → State G → m (x.Reply × State G)
  | .ora z, s => (·, s) <$> η.lift (call z)
  | .look, s => pure ((s.tags, s.runs.map (·.log.head?.elim .other (·.1.step)), s.stored.map fun y => (y.1, y.2.1)), s)
  | .next c r p, s => do
    let some a := s.runs[c]? | pure (.quiet, s)
    let some y := a.take s.tags (fun _ => False) r p | pure (.quiet, s)
    let s := { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }
    y.elim (fun x => pure (x, s)) (State.settle η c · s)
  | .sign c ts msg, s => do
    let some a := s.runs[c]? | pure (.quiet, s)
    let some (some pool) := a.result | pure (.quiet, s)
    let met := s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0
    if ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧ met ≤ G.maxAttempts then
      let left : ReadyBatch := { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }
      State.settle η s.runs.length ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg) { s with
        attemptsSpent := met, runs := s.runs.set c { a with result := some (some left) } ++
          [⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩] }
    else pure (.quiet, s)
  | .fastSign c ts msg x, s => do
    let some a := s.runs[c]? | pure (.quiet, s)
    let some (some pool) := a.result | pure (.quiet, s)
    let met := s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0
    if ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧ met ≤ G.maxAttempts ∧ a.party ∈ a.transcript.task.signers then
      let left : ReadyBatch := { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }
      State.fastSettle η s.runs.length x (fastSigning a.transcript.task a.party pool ts msg) { s with
        attemptsSpent := met, runs := s.runs.set c { a with result := some (some left) } ++
          [⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩] }
    else pure (.quiet, s)
  | .fastNext c r x, s => do
    let (some a, some k) := (s.runs[c]?, s.fast.waits.lookup c) | pure (.quiet, s)
    State.fastSettle η c x (k r 0) { s with
      runs := s.runs.set c { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }, fast.waits := s.fast.waits.filter (·.1 ≠ c) }
  | .peek c r, s => do
    let (some a, some k) := (s.runs[c]?, s.fast.waits.lookup c) | pure (.other, s)
    (·, s) <$> State.peek η a s (k r 0)

/-- A run before the commit point holds what private parts gave it, and its dithers. -/
abbrev PrepRun (G : Setup) := Run G (Private G × (ℕ → Pair)) (PartyState G) Empty (fun _ => Unit) (PrepResult G)
/-- The streams of one session, for each ordered pair of parties. -/
abbrev Table (G : Setup) := Party G → Party G → PairStreams
instance : Fintype PairStreams := have : Finite Twin := inferInstance; .ofFinite _
instance : Fintype (Table G) := have : Finite (Party G → PairStreams) := inferInstance; .ofFinite _
/-- The state before the commit point. committed lists, oldest first, each session in which some party has committed, with
what is added to each party's outputs there. The game adds 0. -/
structure World (G : Setup) where
  (runs : List (PrepRun G)) (tags : List (Tag G)) (tables : List (SessionId G × Table G)) (committed : List (SessionId G × (Party G → OutputShares)))
variable (w : World G)
/-- All that run a holds. -/
def World.own (a : PrepRun G) : PartyState G := let T := (a.transcript.sid.bind (w.tables.lookup ·)).getD 0
  ⟨fun j => (a.own.1.named j).getD (if j ∈ G.corrupt then 0 else (T a.party j, T j a.party)), a.own.1.received, a.own.2⟩
/-- The run of party j in the session of d. -/
def World.peerRun (d : Transcript G) (j : Party G) : Option (PrepRun G) := w.runs.find? fun b => b.party = j ∧ b.transcript.sid.isSome ∧ b.transcript.sid = d.sid
/-- The coordinator has named the streams between a's party and j at one of the two ends. -/
def World.KeysDiffer (a : PrepRun G) (j : Party G) : Prop := a.own.1.named j ≠ none ∨ ∃ b ∈ w.peerRun a.transcript j, b.own.1.named a.party ≠ none
/-- What the steps ask of their surroundings: the streams of a new session, dithers, the test that the party holds the
key, what the first commit in a session adds to outputs, the entry at a commit, and the later moves. -/
structure Mode (G : Setup) (m : Type → Type u) where
  (table : World G → m (Table G)) (dither : World G → PrepRun G → m (ℕ → Pair)) (takes : Task G → Party G → m Bool)
  (firstCommit : World G → PrepRun G → PrepResult G → m (Party G → OutputShares)) (enter : Entry G → m (Response G)) (online : (x : OnlineMove G) → m x.Reply)
variable (ρ : Task G → Plan) (μ : Mode G m)
/-- Run a passes its commit point with the outputs κ. -/
def World.commit (a : PrepRun G) (κ : PrepResult G) : m (Response G × World G) := a.transcript.sid.elim (pure (.quiet, w)) fun I => do
  let w ← if (w.committed.lookup I).isSome then pure w else (fun v => { w with committed := w.committed ++ [(I, v)] }) <$> μ.firstCommit w a κ
  let no := (w.committed.map (·.1)).idxOf I; let o := w.own a
  (·, w) <$> μ.enter ⟨a.party, a.transcript.afterCommit, no, (w.committed.take no).countP (·.1.1 matches .keygen _), κ.revealed,
    κ.out a.party o + Pi.single .pad (padOver a.party (a.transcript.task.padSet a.party) o.streams .online) + (w.committed.lookup I).getD 0 a.party⟩
/-- Run number c, which is a, goes on with the steps p. -/
def World.settle (c : ℕ) (a : PrepRun G) : PreCommit G (PrepResult G) → m (Response G × World G)
  | .send s k => let b := s.body ({ w with runs := w.runs.set c a }.own a); let y := a.send s b k w.tags
    pure (.sent b, { w with runs := w.runs.set c y.1, tags := y.2 })
  | .done κ => let a := { a with result := κ }; World.commit { w with runs := w.runs.set c a } μ a κ
  | _ => pure (.quiet, { w with runs := w.runs.set c a })
/-- What a run holds of private parts once reply n + 1 has come. -/
def Task.receives (t : Task G) (n : ℕ) (old new : Bool → Party G → Vals) : Bool → Party G → Vals := if t.slots = 0 then (if n = 1 then new else old)
  else fun b j x => let e := place t b (n + 1); if e ≤ x ∧ x < place t b (n + 2) then new b j (x - e) else old b j x
/-- The cap on runs of this kind. -/
def Task.cap : Task G → ℕ × ℕ | .keygen _ => (0, G.maxKeys) | .batch .. => (1, G.maxBatches) | .reshare .. => (2, G.maxReshares)
/-- The adversary's moves: start a run at honest party j, give run c a reply, tell it to abort, look at tags and the
number of runs, or make a move after the commit point. -/
inductive Move (G : Setup)
  | start (j : Party G) (t : Task G) | reply (c : ℕ) (r : Broadcast G) (p : Private G) | abort (c : ℕ) | look | online (x : OnlineMove G)
/-- The log of tags with the number of runs, the reply to a later move, or what the party says. -/
abbrev Move.Reply : Move G → Type | look => List (Tag G) × ℕ | online x => x.Reply | _ => Response G
/-- The oracle calls. -/
def Move.isOra : Move G → Bool | online (.ora _) => true | _ => false
/-- The game's answers. A batch that is told to abort while it waits, after its first reply and before it sends the echo of its commit point, discloses all its streams and dithers. -/
def answer : (x : Move G) → World G → m (x.Reply × World G)
  | .online x, w => (·, w) <$> μ.online x
  | .look, w => pure ((w.tags, w.runs.length), w)
  | .start j t, w => do
    if t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ w.runs.length < G.maxRuns ∧ (← μ.takes t j) ∧
        (t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) then
      let a : PrepRun G := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩
      World.settle { w with runs := w.runs ++ [a] } μ w.runs.length a ((ρ t).party t j)
    else pure (.quiet, w)
  | .reply c r p, w => do
    let some a := w.runs[c]? | pure (.quiet, w)
    let n := a.transcript.past.length
    let some y := a.take w.tags (fun j => n = 2 ∧ w.KeysDiffer a j) r p | pure (.quiet, w)
    let y := if n = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) then .inl .quiet else y
    let .inr k := y | pure (y.getLeft?.getD .quiet, { w with runs := w.runs.set c { a with wait := none } })
    let d : Transcript G := ⟨a.transcript.task, r :: a.transcript.past⟩
    let w ← match d.sid with
      | some I => if (w.tables.lookup I).isSome then pure w else (fun T => { w with tables := (I, T) :: w.tables }) <$> μ.table w
      | none => pure w
    let b : PrepRun G := { a with transcript := d, wait := none }
    let v ← if n = 1 ∧ a.party ∈ d.task.rounders ∧ d.task.attempts ≠ 0 then μ.dither w b else pure a.own.2
    let named (j : Party G) := if j ∈ G.corrupt ∨ d.task matches .keygen _ ∨ j ∈ d.task.receivers ∨ a.party ∈ d.task.receivers then p.named j else none
    w.settle μ c { b with own := (⟨if n = 0 then named else a.own.1.named, d.task.receives n a.own.1.received p.received, ∅⟩, v) } k
  | .abort c, w => do
    let some a := w.runs[c]? | pure (.quiet, w)
    let w' := { w with runs := w.runs.set c { a with wait := none } }
    pure (if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then
      .disclosed (w.own a).streams a.own.2 else .quiet, w')

/-- The steps around given hooks and a given first commit. -/
def mode {m : Type → Type 1} [Monad m] (η : Hooks G m) (first : World G → PrepRun G → PrepResult G → m (Party G → OutputShares)) :
    Mode G (StateT (State G) m) where
  table _ s := (·, s) <$> η.lift (sample (unif _))
  dither _ a s := (fun v => (nth v, s)) <$> η.lift (sample (each 64 fun _ => dither a.transcript.task.roundingRow))
  takes t j s := pure ((s.share t j).isSome, s)
  firstCommit w a κ s := (·, s) <$> first w a κ
  enter := State.enter η
  online := State.answer η
/-- A party's wide integer masks. -/
def drawWideMask : X Vals := (fun v k => (nth v k : ℤ)) <$> sample (each 1301 fun _ => Moulin.Sampler.wide (13, 0))
/-- The last message that a run formed under a pad. -/
def State.last (s : State G) (a : OnlineRun G) : Vals := (s.fast.marks.lookup (a.party, ⟨a.transcript.task, a.transcript.past.tail⟩)).getD 0
/-- A run keeps its padded message and gives the part that leaves. -/
def State.formed (s : State G) (a : OnlineRun G) (f : Outgoing G OutputShares) (y : Vals) : Vals × State G :=
  (f.shown y, { s with fast.marks := ((a.party, a.transcript), y) :: s.fast.marks })
/-- A message of the fast phase under its pad. The signer sends zeros if its verdict fails. -/
def State.padded (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) : X (Vals × State G) := let d := a.transcript
  if f.holds (s.last a) then do
    let v ← (s.fast.pads.lookup d).elim
      ((fun π j => padOver j (d.task.signers \ G.corrupt) (fun i => (π j i, π i j)) .online) <$> sample (unif (Table G))) pure
    pure (State.formed { s with fast.pads := (d, v) :: s.fast.pads } a f ((f.body (additiveShares d.task a.party a.own.2)).sum + v a.party + x))
  else pure (0, s)
/-- The hooks of the game: oracles answer, each party draws its wide masks, nothing is added before a step, and a message of the fast phase gets its pad. -/
def realHooks : Hooks G X := ⟨id, fun _ => drawWideMask, fun _ _ => pure, State.padded⟩
/-- The states before and after the commit point. -/
abbrev GameState (G : Setup) := World G × State G
/-- The empty state. -/
def GameState.init : GameState G := (⟨[], [], [], []⟩, ⟨[], [], [], [], [], 0, {}⟩)
/-- The answer to a move, on both states. -/
def host {m : Type → Type 1} [Monad m] (μ : Mode G (StateT (State G) m)) (x : Move G) (z : GameState G) : m (x.Reply × GameState G) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (answer Task.plan μ x z.1).run z.2
/-- An adversary over ideal channels. -/
abbrev Adversary (G : Setup) (α : Type) := Unit → Prog (Move G) Move.Reply α
/-- The game, whose verdict is the step last on the adversary's output and the final state. -/
def game (last : α → State G → X Bool) : Game Unit (Move.Reply (G := G)) α :=
  .on Ora.law (pure ((), GameState.init)) (host (mode realHooks fun _ _ _ => pure 0)) fun a z => last a z.2
end MoulinHelped.Adaptive
