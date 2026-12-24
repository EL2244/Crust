import Common.Threshold
import Common.Tools.Prog
import MoulinMajority.Adaptive.Model.Game
import MoulinMajority.Sessions.Statement
/-! # The steps of a party, on the types of the game with falls

A copy of `Sessions/Party` for the tasks and messages of `Adaptive/Static/Model`, with no change in the code. No step reads the set of
fallen parties. The last part has the set-up, which plays the game with falls. -/
open Common.Threshold
noncomputable section
namespace MoulinMajority.Adaptive.Sessions
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.Sessions (Mac)
variable {G : Setup} {V α β O Q : Type} {R : Q → Type}

/-- The rest of a command: the task of a batch, or the attempts to spend. -/
inductive Aux (G : Setup) | task (t : Task G) | attempts (ts : List ℕ)
/-- The set-up publishes the public parts of the shares that parties keep, and a value of its choice. -/
abbrev types (G : Setup) (V : Type) : Types :=
  { Id := Party G, Card := Party G, Pub := List KeyInfo × V, Key := Shared.Gauss.Key × Vec 6 (Fin 1024), Msg := Bytes, Sig := Sig, Aux := Aux G }
/-- The key of a kept share, with the parties of all committees that keep shares under its number, and the threshold that
level gives for this number. -/
def holding (G : Setup) (V : Type) (level : List KeyInfo → ℕ → ℕ) (l : List KeyInfo) (key : KeyInfo) : Holding (types G V) :=
  ⟨(key.rho, high key.t), level l key.keyNo, {j | ∃ k ∈ l, k.keyNo = key.keyNo ∧ k.committee = G.committee j}, key.keyNo⟩

/-- A call of an oracle, the stream to or from party j, a tag for j, and the test of a tag from j. t is the task of the
batch, late holds after the commit point, past lists the replies so far, and e is the value that the tag covers. -/
inductive Need (G : Setup)
  | ora (z : Ora) | stream (t : Task G) (j : Party G) (out : Bool)
  | tag (t : Task G) (j : Party G) (late : Bool) (past : List (Broadcast G)) (e : Vals)
  | check (t : Task G) (j : Party G) (late : Bool) (past : List (Broadcast G)) (e : Vals) (y : Mac)
abbrev Need.Ans : Need G → Type | ora z => z.Ans | stream .. => PairStreams | tag .. => Mac | check .. => Bool
abbrev Code (G : Setup) := Prog (Need G) Need.Ans
/-- A party's run up to the commit point, with its streams, private parts and dithers. -/
abbrev Batch (G : Setup) := Run G (PartyState G) (PartyState G) Empty (fun _ => Unit) (PrepResult G)
/-- A run after the commit point, with the party's shares of the outputs. -/
abbrev Phase (G : Setup) := Run G OutputShares OutputShares Ask Ask.Ans (Option ReadyBatch)
/-- The batch up to its commit point, and the phases after it: 0 is the load of the key, and each other number an online
phase. -/
structure Memory (G : Setup) where (batch : Option (Batch G) := none) (phases : ℕ → Option (Phase G) := fun _ => none)
/-- A reply of the coordinator with its private parts and the tags of the other parties, or the order to abort and
disclose. -/
inductive In (G : Setup) | reply (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) | stop
/-- The party's message, and its tag for each party. -/
abbrev Out (G : Setup) := Response G × (Party G → Mac)
abbrev Shares (G : Setup) := List (Party G × KeyInfo × Vals)
/-- The dithers of each party. A party reads its own. -/
abbrev Coins (G : Setup) := Party G → Fin 64 → Pair
/-- The party's stored share for the task. -/
def share (l : Shares G) (t : Task G) (i : Party G) : Option Vals := State.share ⟨[], [], l, [], [], 0⟩ t i

variable (t : Task G) (late : Bool) (a : Run G O O Q R β)
/-- The tests on a reply, as in Model/Game, where the party tests each tag under its pair key. -/
def hear (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) : Code G (Option (Response G ⊕ PartySteps G O Q R β)) :=
  match a.wait, a.log.head? with
  | some k, some (s, b) => do
    let l := if s.spread then handed false else r.list
    let ok ← each G.n fun j => call (Need.check t j late a.transcript.past (l j) (tags j))
    pure (some (if s.lists ∧ l a.party ≠ b.entry a.party then .inl .quiet else
      ((s.echo.erase a.party).filter (ok · = false)).min.elim (.inr (k r l)) (.inl <| .complaint ·)))
  | _, _ => pure none
/-- The run sends its next message, with tags if the party is a sender of this echo, or it ends. -/
def send : PartySteps G O Q R β → Code G (Out G × Run G O O Q R β)
  | .send s k => do
    let b := s.body a.own
    let tags ← if a.party ∈ s.echo then each G.n fun j => call (Need.tag t j late a.transcript.past (b.entry j)) else pure 0
    pure ((.sent b, tags), { a with wait := some k, log := (s, b) :: a.log })
  | .done y => pure ((.quiet, 0), { a with result := some y })
  | _ => pure ((.quiet, 0), a)
/-- The calls of the oracles that the steps after the commit point make. The load and the online phases store nothing. -/
def answered : (x : Ask) → X x.Ans
  | .matrix rho => call (Ora.a rho)
  | .weights rid ω => call (Ora.tie rid ω)
  | .spend key A msg => digest hash (key.pk A) msg
  | .offsets r A mu wt => (fun v τ => if h : τ < 32 then v ⟨τ, h⟩ else none) <$>
      each 32 fun τ => (wt τ).elim (pure none) (pickOffset r hash A mu)
  | .store .. | .report _ => pure ()
/-- The steps up to the next message. -/
def asked : PostCommit G β → X (PostCommit G β)
  | .ask x k => answered x >>= fun y => asked (k y)
  | p => pure p
def proceed (a : Phase G) (p : PostCommit G (Option ReadyBatch)) : Code G (Out G × Phase G) := do
  send t true a (← (asked p).via fun z => call (Need.ora z))

variable (level : List KeyInfo → ℕ → ℕ) (i : Party G) (l : Shares G) (c : Coins G) (m : Memory G)
def idle : Code G (Out G × Memory G) := pure ((.quiet, 0), m)
/-- The start of a batch: the party fetches its streams and sends its message of round 2. -/
def begin : Code G (Out G × Memory G) :=
  if m.batch = none ∧ t.Ok ∧ t matches .batch .. ∧ i ∈ t.parties ∧ (share l t i).isSome then do
    let keys ← each G.n fun j => do pure (← call (Need.stream t j true), ← call (Need.stream t j false))
    let p := match t.plan.party t i with | .send _ k => k {} 0 | p => p
    let y ← send t false ⟨i, ⟨t, [{}]⟩, ⟨keys, 0, 0⟩, [], none, none⟩ p
    pure (y.1, { m with batch := some y.2 })
  else idle m
/-- The commit point, with the outputs κ, and the first step of the load. -/
def commit (a : Batch G) (κ : PrepResult G) : Code G (Out G × Memory G) := let d := a.transcript.afterCommit
  match d.task with
  | .batch _ key _ => do
    let out := κ.out i a.own + Pi.single .pad (padOver i a.transcript.task.parties a.own.streams .online)
    let y ← proceed a.transcript.task ⟨i, d, update out .key ((share l d.task i).getD 0), [], none, none⟩
      (some <$> openMaskedKey d.task i key (d.reply 4).word κ.revealed)
    pure (y.1, ⟨some a, update m.phases 0 (some y.2)⟩)
  | _ => idle m
/-- A reply before the commit point. -/
def replyBefore (a : Batch G) (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) : Code G (Out G × Memory G) := do
  let t := a.transcript.task; let n := a.transcript.past.length
  match ← hear t false a r handed tags with
  | none => idle m
  | some (.inl y) => pure ((y, 0), { m with batch := some { a with wait := none } })
  | some (.inr p) =>
    let own : PartyState G := ⟨a.own.streams, t.receives n a.own.received handed,
      if n = 1 ∧ i ∈ t.rounders ∧ t.attempts ≠ 0 then nth (c i) else a.own.dither⟩
    let a := { a with transcript := ⟨t, r :: a.transcript.past⟩, own := own, wait := none }
    match p with
    | .done κ => commit i l m a κ
    | p => (fun y => (y.1, { m with batch := some y.2 })) <$> send t false a p
/-- A reply to phase k. -/
def replyAfter (k : ℕ) (a : Phase G) (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) : Code G (Out G × Memory G) := do
  let some y ← hear t true a r handed tags | idle m
  let a := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none }
  let y ← y.elim (fun y => pure ((y, 0), a)) (proceed t a)
  pure (y.1, { m with phases := update m.phases k (some y.2) })
/-- An online phase on at most 32 attempts, for a request that names the key and the holders of the batch. -/
def sign (k : ℕ) (a : Phase G) (r : Request (types G V)) (ts : List ℕ) : Code G (Out G × Memory G) := match a.transcript.task, a.result with
  | .batch S key _, some (some pool) =>
    if m.phases k = none ∧ r.share = holding G V level (l.map (·.2.1)) key ∧ r.signers = S ∧ ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧
        ∀ τ ∈ ts, pool.image τ ≠ none then do
      let left : ReadyBatch := { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }
      let y ← proceed t ⟨i, ⟨a.transcript.task, { request := (ts, r.msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
        ((fun _ => none) <$> signing a.transcript.task i pool ts r.msg)
      pure (y.1, { m with phases := update (update m.phases 0 (some { a with result := some (some left) })) k (some y.2) })
    else idle m
  | _, _ => idle m
/-- Abort and disclose: the party shows the streams and dithers of a batch that it has not locked. -/
def stop (a : Batch G) : Code G (Out G × Memory G) :=
  pure ((if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then .disclosed a.own.streams a.own.dither
    else .quiet, 0), { m with batch := some { a with wait := none } })
/-- One step on the input x of run number k of the session. A reply that names attempts to spend is dropped, since a
command alone opens an online phase. -/
def step (k : ℕ) (x : Command (types G V) ⊕ In G) : Code G (Out G × Memory G) := match k, x, m.batch with
  | 0, .inl (.other (.task t)), _ => begin t i l m
  | k + 1, .inl (.sign r@⟨_, _, _, .attempts ts⟩), some a => (m.phases 0).elim (idle m) fun b => sign a.transcript.task level i l m (k + 1) b r ts
  | k, .inr (.reply r handed tags), some a => if r.request.1 ≠ [] then idle m else match m.phases k with
    | some b => replyAfter a.transcript.task m k b r handed tags
    | none => if k = 0 then replyBefore i l c m a r handed tags else idle m
  | 0, .inr .stop, some a => stop m a
  | _, _, _ => idle m

/-! ## The set-up -/
/-- A set-up plays moves and falls of the game, and names a public value and the shares to keep. -/
abbrev Driver (G : Setup) (V : Type) := Prog (Act G) Act.Reply (V × (KeyInfo → Bool))
/-- The pair of two parties, in order. -/
def pairOf (a b : Party G) : Party G × Party G := (min a b, max a b)
/-- What party i keeps: its own shares, and the public parts of the others. -/
def mine (l : Shares G) (i : Party G) : Shares G := l.map fun y => if y.1 = i then y else (y.1, y.2.1, 0)
/-- A key counts if a share of it is kept, all kept shares with its number carry one public key, and the threshold of the holding is at
most that of each committee that keeps them. -/
def Given (level : List KeyInfo → ℕ → ℕ) (pub : (types G V).Pub) (h : Holding (types G V)) : Prop := ∃ key ∈ pub.1, holding G V level pub.1 key = h ∧
  ∀ k ∈ pub.1, k.keyNo = key.keyNo → holding G V level pub.1 k = h ∧ h.com.T ≤ G.threshold k.committee
/-- The acts that start a batch. -/
def startsBatch : Act G → Bool | .move (.start _ (.batch ..)) => true | _ => false
/-- The starts of runs of kind k (0 for key generations, 2 for resharings) at the least party of the run outside F. -/
def leadsAt (F : Finset (Party G)) (k : ℕ) : Act G → Bool
  | .move (.start j t) => decide (@Task.IsLeader (Bad.of F) G t j ∧ t.cap.1 = k) | _ => false
/-- The set-up starts no batch. It makes at most n₀ calls and M₀ other acts, of which S₀ start a run. It keeps the caps on key
generations and resharings whichever parties fall. The caps leave room for M steps. -/
def Room (D : Driver G V) (n₀ M₀ S₀ M : ℕ) : Prop := Law.Calls startsBatch D 0 ∧ Law.Calls Act.isOra D n₀ ∧
  Law.Calls (!Act.isOra ·) D M₀ ∧ Law.Calls (· matches .move (.start ..)) D S₀ ∧
  (∀ F, Law.Calls (leadsAt F 0) D G.maxKeys ∧ Law.Calls (leadsAt F 2) D G.maxReshares) ∧
  S₀ + min G.n 128 * M ≤ G.maxRuns ∧ M ≤ G.maxBatches ∧ 32 * M ≤ G.maxAttempts
end MoulinMajority.Adaptive.Sessions
