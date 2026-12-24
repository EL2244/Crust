import Shamir.Spec.Programs
import Rep3.Spec.RealGame
/-!
# The forgery game of def:tsuf for t of n members, with no ideal box

This follows Rep3/Spec/RealGame.lean. All n members form the committee, and every stream is AES in counter mode under its own seed.
-/
namespace Faest.Shamir.E2E
open Rep3 (K Program Output withHash)
open Rep3.E2E (slice readPub Holding)
open Prog hiding pure bind
open List (range finRange)
open Group (Sid Coins lazily)
variable {α : Type} {G : Group}

inductive Job (G : Group) where
  | keyGen
  | presign (batch : Batch G) (nonce : Bits)
  deriving DecidableEq

def update (f : Job G → α) (job : Job G) (a : α) : Job G → α := fun j => if j = job then a else f j

structure Session (G : Group) where
  batch : Batch G
  nonce : Bits
  index : Nat

def Session.job (s : Session G) : Job G := .presign s.batch s.nonce

/-- A session as an input of the PRF. The encoding is injective. -/
def Session.sid (s : Session G) : Sid G :=
  ⟨s.batch.compact :: s.batch.normal :: s.batch.early ::
    (List.replicate s.batch.size true ++ false :: (List.replicate s.index true ++ false :: s.nonce)), s.batch.first, s.batch.signers⟩

structure Scenario where
  G : Group
  /-- any member -/
  someone : G.Party
  H : Query → G.C.Ans
  prf : Static.Prf G
  (seedLabel pairLabel : Sid G → Bits)
  /-- the encoding of a stream's counter -/
  counter : Nat → BitVec 128
  /-- whether an owner deals the key; if not, the box generates it -/
  dealt : Bool
  retries : Nat
  /-- the corruptions that the MPC tolerates, its streams, the bits that each instance reads from one, and the hash of its comparisons -/
  d : Nat
  ids : List (StreamId G.n)
  length : Job G → Nat
  hash : Msg → K × K
  protocol : Job G → PK G.C.P → Protocol G.n
  corrupt : List G.Party
  /-- Honest signers start at most this many sessions. -/
  qp : Nat

namespace Scenario
variable (D : Scenario)

abbrev C : Ctx := D.G.C
def corrupted : Members D.G.n := (· ∈ D.corrupt)

def program : Job D.G → PK D.C.P → Program
  | .keyGen, _ => keyGenProgram D.G D.retries
  | .presign b _, pk => presignProgram D.H pk b

def roles : Job D.G → Roles D.G.n
  | .keyGen => keyGenRoles D.someone
  | .presign b _ => b.roles D.someone

def frame (job : Job D.G) : Frame D.G.n := ⟨D.d, D.roles job, D.ids, D.length job, D.hash⟩

end Scenario

/-! ## The instances -/

/-- The seed is an AES-128 key and a block s (ass:ctr). -/
def ctrStream (counter : Nat → BitVec 128) (seed : Seed) : Rep3.Stream := fun k =>
  (aes 128 seed.1.val (seed.2.val ^^^ counter (k / 128))).getLsbD (k % 128)

/-- One uniform string for each stream. -/
def drawStrings {S : Sig} {n : Nat} (ids : List (StreamId n)) : Prog S (StreamId n → Seed) := do
  let l ← mapList (fun _ => do pure ((⟨← bits 128⟩, ⟨← bits 128⟩) : Seed)) ids
  pure fun s => l.getD (ids.idxOf s) (0, 0)

structure Move (G : Group) where
  job : Job G
  action : Action G.n
  pk : PK G.C.P := ⟨0, 0⟩

abbrev Boxes (G : Group) : Sig := ⟨Move G, fun _ => View G.n Output⟩

def realBoxes (D : Scenario) (m : Move D.G) (nets : Job D.G → Net D.G.n Output) :
    Prog Sig.empty (View D.G.n Output × (Job D.G → Net D.G.n Output)) := do
  let fresh ← match m.action with | .join .. => drawStrings D.ids | _ => pure fun _ => (0, 0)
  let N := (nets m.job).act D.corrupted
    (fun i => (D.protocol m.job m.pk).start D.ids (fun _ => ctrStream D.counter) fresh i) m.action
  pure (N.view D.corrupted, update nets m.job N)

/-! ## What a member puts into an instance, and reads from its output -/

def readKey (i : G.Party) (r : Output) : Option (Holding G.C) :=
  match r.opened.dropWhile id with
  | [] => none
  | _ :: l => some (⟨slice l 0 _, slice l G.C.P.nx _⟩, Vector.ofFn fun c => ⟨slice (r.given 0) (G.C.P.lam * (3 * i + c)) _⟩)

def ticketEntries (b : Batch G) : List Nat := range 7 ++ b.signers.flatMap fun i : G.Party => [7 + i.val, 7 + G.n + i.val, 7 + G.n + G.n + i.val]
def ticketPart (b : Batch G) (s : G.Ticket) : List G.K := (ticketEntries b).map (s.getD · 0)
def wordPart (b : Batch G) (y : G.Word) : List G.K := (range 7 ++ b.signers.map fun i : G.Party => 7 + i.val).map (y.getD · 0)
def treePart (b : Batch G) (v : G.Nodes) : List G.K := v.toList.take b.treeWidth

/-- Step P1, given the expansion of the signer's seed for each session. -/
def signerInput (b : Batch G) (i : G.Party) (share : G.Triple) (sessions : List (Coins G)) : Input := fun a =>
  if a ≠ 0 ∨ i ∉ b.signers then [] else
  bitsK (List.replicate (b.blockAt i) 0 ++ ((if i ∈ b.first.toList then share.toList else [0, 0, 0]) ++
    sessions.flatMap fun c => c.δ.toList ++ c.β :: (ticketPart b c.s ++ treePart b c.pad)))

/-! ## The adversary's interface -/

inductive Call (G : Group) where
  | join (job : Job G) (i : G.Party) (ident : Bits)
  | send (job : Job G) (c j : G.Party) (m : Msg)
  | deliver (job : Job G) (i j : G.Party)
  /-- key c is the key that i shares with the corrupt member c, which may even change from call to call -/
  | round1 (s : Session G) (i : G.Party) (Q : G.Quorum) (msg : Bits) (key : G.Party → G.Seed)
  | round2 (s : Session G) (i : G.Party) (msg : Bits) (a : Vector G.K 7) (m : G.K)
  | sign (msg : Bits) (rho : G.C.Key)

abbrev Api (G : Group) : Sig := ⟨Call G, fun
  | .join .. => Option (View G.n Bits)
  | .send .. => View G.n Bits
  | .deliver .. => View G.n Bits
  | .round1 .. => Option (List G.K)
  | .round2 .. => G.Reply
  | .sign .. => Option (Signature G.C.P)⟩

/-- If the key is dealt, the adversary starts with pk and the corrupt members' shares. -/
abbrev Dealt (G : Group) := Option (PK G.C.P × (G.Party → Option G.Triple))
abbrev Adversary (G : Group) := Dealt G → Prog (Api G) (Bits × List Bits)

def Call.isRequest : Call G → Bool | .round1 .. | .round2 .. => true | _ => false
def Call.isSign : Call G → Bool | .sign .. => true | _ => false

def Adversary.Bounded (A : Adversary G) (qr qs : Nat) : Prop :=
  ∀ start, (A start).AtMost Call.isRequest qr ∧ (A start).AtMost Call.isSign qs

/-- The adversary sees all of an instance but the honest members' private outputs. -/
def shown {n : Nat} (v : View n Output) : View n Bits :=
  ⟨v.messages, fun i => match v.status i with | .waiting => .waiting | .stopped => .stopped | .output r => .output r.opened⟩

def outputs {n : Nat} (v : View n α) (i : Fin n) : Option α := match v.status i with | .output r => some r | _ => none

/-! ## The honest members -/

inductive Need (G : Group) where
  | box (m : Move G)
  | key (name : Static.KeyName G)

abbrev Needs (G : Group) : Sig := ⟨Need G, fun | .box _ => View G.n Output | .key _ => G.Seed⟩

def keys (G : Group) : (q : Need G) → Static.Keyring G → Prog (Boxes G) ((Needs G).R q × Static.Keyring G)
  | .box m, s => .query m fun v => pure (v, s)
  | .key name, s => lazily (bits _) name s

structure Owner (G : Group) where
  k : G.C.Key
  pk : PK G.C.P
  share : G.Party → G.Triple

structure Memory (G : Group) where
  output : Job G → G.Party → Option Output := fun _ _ => none
  started : List (Batch G × Bits) := []
  votes : List G.Vote := []
  signed : G.C.Signed := []

namespace Scenario
variable (D : Scenario) (owner : Option (Owner D.G))

def holding (s : Memory D.G) (i : D.G.Party) : Option (Holding D.C) :=
  if i ∈ D.corrupt then none else
  match owner with
  | some o => some (o.pk, o.share i)
  | none => (s.output .keyGen i).bind (readKey i)

/-- The started batches once member i has joined this one, unless it is malformed or exceeds the budget. -/
def starting (started : List (Batch D.G × Bits)) (b : Batch D.G) (nonce : Bits) (i : D.G.Party) : Option (List (Batch D.G × Bits)) :=
  let started := if i ∈ b.signers ∧ (b, nonce) ∉ started then (b, nonce) :: started else started
  if b.proper ∧ (started.map (·.1.size)).sum ≤ D.qp then some started else none

def ready (s : Memory D.G) (ses : Session D.G) (i : D.G.Party) : Option (PK D.C.P × D.C.Ch2) :=
  if i ∈ ses.batch.signers ∧ ses.index < ses.batch.size then
    (D.holding owner s i).bind fun h => (s.output ses.job i).bind fun r =>
      (readPub D.C D.H h.1 ses.batch.size r.opened ses.index).map fun pub => (h.1, pub.ch2)
  else none

def expand (pk : PK D.C.P) (ses : Session D.G) (i : D.G.Party) : Prog (Needs D.G) (Coins D.G) :=
  .query (.key (D.seedLabel ses.sid, [i])) fun κ => pure (D.prf.coins κ (withHash D.H (D.C.label pk), ses.sid, i))

def mask (pk : PK D.C.P) (r : D.G.Request) (corruptKey : D.G.Party → D.G.Seed) (i j : D.G.Party) : Prog (Needs D.G) D.G.Word :=
  let ij := D.G.pair i j
  let under (key : D.G.Seed) := pure (D.prf.mask key (withHash D.H (D.C.label pk), r, ij))
  if j ∈ D.corrupt then under (corruptKey j) else .query (.key (D.pairLabel r.sid, [ij.1, ij.2])) under

def move (m : Move D.G) (s : Memory D.G) : Prog (Needs D.G) (View D.G.n Bits × Memory D.G) :=
  .query (.box m) fun v => pure (shown v, { s with output := update s.output m.job (outputs v) })

def parties : (q : Call D.G) → Memory D.G → Prog (Needs D.G) ((Api D.G).R q × Memory D.G)
  | .join .keyGen i ident, s =>
    if i ∈ D.corrupt ∨ owner.isSome then pure (none, s) else do
    let r ← D.move { job := .keyGen, action := .join i ident fun _ => [] } s
    pure (some r.1, r.2)
  | .join (.presign b nonce) i ident, s =>
    match D.holding owner s i, D.starting s.started b nonce i with
    | some (pk, share), some started => do
      let sessions ← mapList (fun j => D.expand pk ⟨b, nonce, j⟩ i) (if i ∈ b.signers then range b.size else [])
      let r ← D.move ⟨.presign b nonce, .join i ident (signerInput b i share sessions), pk⟩ { s with started }
      pure (some r.1, r.2)
    | _, _ => pure (none, s)
  | .send job c j m, s => D.move { job, action := .send c j m } s
  | .deliver job i j, s => D.move { job, action := .deliver i j } s
  | .round1 ses i Q msg key, s =>
    match D.ready owner s ses i with
    | none => pure (none, s)
    | some (pk, _) =>
      if ¬ Q[i] ∨ ¬ D.G.isQuorum ses.sid Q then pure (none, s) else do
      let r : D.G.Request := ⟨ses.sid, Q, withHash D.H (D.C.digest pk msg)⟩
      let coins ← D.expand pk ses i
      let masks ← mapList (D.mask pk r key i) ((D.G.members Q).filter (· ≠ i))
      pure (some (wordPart ses.batch (D.G.round1 coins i Q r.mu masks)), { s with votes := ⟨r, i, msg⟩ :: s.votes })
  | .round2 ses i msg a m, s =>
    match D.ready owner s ses i with
    | none => pure (.refused, s)
    | some (pk, ch2) => do
      let mu := withHash D.H (D.C.digest pk msg)
      let coins ← D.expand pk ses i
      if m ≠ D.G.mac coins a mu then pure (.badMac, s) else
      pure ((withHash D.H (D.C.challenge ch2 a mu)).elim .noCounter fun c => .pads c (ses.batch.code.release c.1 coins.pad), s)
  | .sign msg rho, s =>
    match owner with
    | none => pure (none, s)
    | some o =>
      let σ := withHash D.H (D.C.sign' o.k o.pk msg rho)
      pure (σ, { s with signed := (msg, σ) :: s.signed })

/-! ## The game -/

def timesSigned (s : Memory D.G) (msg : Bits) : Nat :=
  ((D.G.complete D.corrupt (s.votes.filter (·.msg = msg))).map (·.sid)).eraseDups.length + s.signed.countP (·.1 = msg)

def wins (strong : Bool) (out : Bits × List Bits) (s : Memory D.G) : Bool :=
  D.G.singleUse { corrupt := D.corrupt, votes := s.votes } &&
  ((finRange D.G.n).any fun i => (D.holding owner s i).any fun h => out.2.all fun σ => withHash D.H (D.C.verifyBits' h.1 out.1 σ)) &&
  decide out.2.Nodup && decide (D.timesSigned s out.1 < out.2.length) && (strong || D.timesSigned s out.1 == 0)

def drawOwner {S : Sig} : Prog S (Option (Owner D.G)) :=
  if D.dealt then do
    let key ← D.C.keyGen
    pure (some ⟨key.1, key.2, ← D.G.deal ⟨key.1⟩⟩)
  else pure none

def told : Dealt D.G := owner.map fun o => (o.pk, fun i => if i ∈ D.corrupt then some (o.share i) else none)

/-- Everything but the instances. -/
def experiment (strong : Bool) (A : Adversary D.G) : Prog (Boxes D.G) Bool := do
  let owner ← D.drawOwner
  let r ← ((A (D.told owner)).simulate (D.parties owner) {}).simulate (keys D.G) []
  pure (D.wins owner strong r.1.1 r.1.2)

def advantage (strong : Bool) (A : Adversary D.G) : Rat :=
  (((D.experiment strong A).simulate (realBoxes D) fun _ => {}).bind (.pure ·.1)).prob

end Scenario
end Faest.Shamir.E2E
