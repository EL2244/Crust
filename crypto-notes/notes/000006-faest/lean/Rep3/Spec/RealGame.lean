import Rep3.Spec.Programs
import Rep3.Spec.Worlds
/-!
# The forgery game of `def:tsuf` for `t = 2` among three parties, with no ideal box

The honest parties run `fig:protocol`, and in the place of the box they run an MPC protocol over the channels of `Network.lean`, with
AES in counter mode for every stream. Each party acts on what it has itself received: its own `pk`, shares and `chall₂`. The adversary
plays the corrupt party, the coordinator, the callers and the network, and interleaves all instances as it likes. The hash and the PRF
are fixed functions, which it can compute for itself.
-/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
open List (range)
open Group (Sid Coins lazily)
variable {α : Type}

/-- The identifier of an instance of the box. The sharing and the committee are fixed. -/
inductive Job where
  | keyGen
  | presign (batch : Batch) (nonce : Bits)
  deriving DecidableEq

def update (f : Job → α) (job : Job) (a : α) : Job → α := fun j => if j = job then a else f j

structure Session where
  batch : Batch
  nonce : Bits
  index : Nat

def Session.job (s : Session) : Job := .presign s.batch s.nonce

/-- A session as an input of the PRF. The encoding is injective. -/
def Session.sid (s : Session) (C : Ctx) : Sid (trio C) :=
  ⟨s.batch.compact :: s.batch.normal :: s.batch.early ::
    (List.replicate s.batch.size true ++ false :: (List.replicate s.index true ++ false :: s.nonce)), s.batch.first, s.batch.signers⟩

structure Scenario where
  C : Ctx
  H : Query → C.Ans
  prf : Static.Prf (trio C)
  /-- Sessions with equal labels use the same seeds `κ_i`, for example those of one batch. -/
  seedLabel : Sid (trio C) → Bits
  /-- The same for pair keys. A constant gives long-term keys. -/
  pairLabel : Sid (trio C) → Bits
  /-- the encoding of a stream's counter -/
  counter : Nat → BitVec 128
  /-- whether an owner deals the key; if not, the box generates it -/
  dealt : Bool
  retries : Nat
  /-- For 2-of-2, the party that is no key holder. (An owner deals it a share all the same, which only the adversary can use.) -/
  helper : Option Party
  /-- what a party that holds `pk` runs; the adversary picks a listing through the extended identifier -/
  protocol : Job → PK C.P → Protocol
  corrupt : Option Party
  /-- Honest signers start at most this many sessions, aborted ones included, and refuse a batch that would make more. -/
  qp : Nat

/-- The helper gets no private output. -/
def withhold (helper : Option Party) (o : Output) : Output := ⟨o.opened, fun i => if helper = some i then [] else o.given i⟩
def withholding (helper : Option Party) (P : Program) : Program := ⟨P.inputs, P.coins, fun x coins => withhold helper (P.run x coins)⟩

/-- What `protocol job pk` is meant to compute. -/
def Scenario.program (D : Scenario) : Job → PK D.C.P → Program
  | .keyGen, _ => withholding D.helper (keyGenProgram D.C D.retries)
  | .presign b _, pk => presignProgram D.C D.H pk b

/-! ## The instances -/

/-- The stream of a seed (`ass:ctr`): the seed is an AES-128 key and a block `s`. -/
def ctrStream (counter : Nat → BitVec 128) (seed : Seed) : Stream := fun n =>
  (aes 128 (seed.extractLsb' 0 128) (seed.extractLsb' 128 128 ^^^ counter (n / 128))).getLsbD (n % 128)

/-- An action in one instance. `pk` matters only when a party joins presigning, and is then the one that it has stored. -/
structure Move (C : Ctx) where
  job : Job
  action : Action
  pk : PK C.P := ⟨0, 0⟩

abbrev Boxes (C : Ctx) : Sig := ⟨Move C, fun _ => View Result⟩

def realBoxes (D : Scenario) (m : Move D.C) (nets : Job → Net Result) : Prog Sig.empty (View Result × (Job → Net Result)) := do
  let N ← match m.action with
    | .join i ident input => do
      let fresh := (← bits 256, ← bits 256)
      pure ((nets m.job).join D.corrupt i ((D.protocol m.job m.pk).start (fun _ => ctrStream D.counter) fresh i ident input))
    | .send j x => pure ((nets m.job).send D.corrupt j x)
    | .deliver i j => pure ((nets m.job).deliver i j)
  pure (N.view D.corrupt, update nets m.job N)

/-! ## What a party puts into an instance, and reads from its output -/

/-- The `n` bits from position `start` on. -/
def slice (l : Bits) (start n : Nat) : BitVec n := ofBits n (l.drop start)

/-- `pk` and the shares of `(k, ξ, θ)`. -/
abbrev Holding (C : Ctx) := PK C.P × Vector C.K 3

def readKey (C : Ctx) (r : Result) : Option (Holding C) :=
  match r.1.dropWhile id with
  | [] => none
  | _ :: l => some (⟨slice l 0 _, slice l C.P.nx _⟩, Vector.ofFn fun c => ⟨slice r.2 (C.P.lam * c) _⟩)

/-- The public part of session `j`, if the key check opened 0. -/
def readPub (C : Ctx) (H : Query → C.Ans) (pk : PK C.P) (size : Nat) (opened : Bits) (j : Nat) : Option C.Pub :=
  if slice opened (128 * size) C.P.lam ≠ 0 then none else
  let comAt (i : Nat) := C.P.ncom * ((range i).map C.P.N).sum
  let cmultAt := comAt C.P.tau + C.P.ell * (C.P.tau - 1)
  let dAt := cmultAt + C.P.nmult * 10
  let x := opened.drop (128 * size + C.P.lam + (dAt + C.P.ell) * j)
  let y := opened.drop (128 * size + C.P.lam + (dAt + C.P.ell) * size + C.P.lam * 8 * j)
  let ivpre := slice opened (128 * j) 128
  let coms := (range C.P.tau).map fun i => (range (C.P.N i)).map fun l => slice x (comAt i + C.P.ncom * l) C.P.ncom
  let c := Vector.ofFn fun i : Fin (C.P.tau - 1) => slice x (comAt C.P.tau + C.P.ell * i) C.P.ell
  let cmult := Vector.ofFn fun i : Fin 10 => slice x (cmultAt + C.P.nmult * i) C.P.nmult
  let d := slice x dAt C.P.ell
  let ut : Vector C.K 4 := Vector.ofFn fun i => ⟨slice y (C.P.lam * i) _⟩
  let vt : Vector C.K 4 := Vector.ofFn fun i => ⟨slice y (C.P.lam * (4 + i)) _⟩
  some ⟨ivpre, coms, c, cmult, d, ut, vt, withHash H do
    let ch1 ← C.hash .H21 (C.z1 (← C.label pk) (← C.hashComs coms) c cmult ivpre) _
    C.hash .H22 (C.z2 ch1 ut vt d) _⟩

/-! The types of `Protocol.lean` have room for a MAC of every party and for the whole tree. These are the parts that a batch uses. -/

def ticketEntries (b : Batch) : List Nat := range 7 ++ b.signers.flatMap fun i : Party => [7 + i.val, 10 + i.val, 13 + i.val]
def ticketPart {C : Ctx} (b : Batch) (s : (trio C).Ticket) : List C.K := (ticketEntries b).map (s.getD · 0)
def wordPart {C : Ctx} (b : Batch) (y : (trio C).Word) : List C.K :=
  (range 7 ++ b.signers.map fun i : Party => 7 + i.val).map (y.getD · 0)
def treePart {C : Ctx} (b : Batch) (v : (trio C).Nodes) : List C.K := v.toList.take (b.treeWidth C)

/-- Step P1, given the expansion of the signer's seed for each session. -/
def signerInput {C : Ctx} (b : Batch) (i : Party) (share : Vector C.K 3) (sessions : List (Coins (trio C))) : Bits :=
  bitsK ((if i ∈ b.first.toList then share.toList else []) ++
    sessions.flatMap fun c => c.δ.toList ++ c.β :: (ticketPart b c.s ++ treePart b c.pad))

/-! ## The adversary's interface -/

inductive Call (C : Ctx) where
  /-- make an honest party join an instance, with this extended identifier -/
  | join (job : Job) (i : Party) (ident : Bits)
  | send (job : Job) (j : Party) (m : Bits)
  | deliver (job : Job) (i j : Party)
  /-- `key` is the key that `i` shares with the corrupt party, which may even change from call to call -/
  | round1 (s : Session) (i : Party) (Q : (trio C).Quorum) (msg : Bits) (key : (trio C).Seed)
  | round2 (s : Session) (i : Party) (msg : Bits) (a : Vector C.K 7) (m : C.K)
  /-- ordinary signing by the owner, if there is one -/
  | sign (msg : Bits) (rho : C.Key)

abbrev Api (C : Ctx) : Sig := ⟨Call C, fun
  | .join .. => Option (View Bits)
  | .send .. => View Bits
  | .deliver .. => View Bits
  | .round1 .. => Option (List C.K)
  | .round2 .. => (trio C).Reply
  | .sign .. => Option (Signature C.P)⟩

/-- If the key is dealt, the adversary starts with `pk` and the corrupt party's shares. -/
abbrev Dealt (C : Ctx) := Option (PK C.P × Option (Vector C.K 3))
abbrev Adversary (C : Ctx) := Dealt C → Prog (Api C) (Bits × List Bits)

def Call.isRequest {C : Ctx} : Call C → Bool | .round1 .. | .round2 .. => true | _ => false
def Call.isSign {C : Ctx} : Call C → Bool | .sign .. => true | _ => false

/-- At most `qr` requests in the two rounds together, and `qs` to the owner. The other calls are unlimited. -/
def Adversary.Bounded {C : Ctx} (A : Adversary C) (qr qs : Nat) : Prop :=
  ∀ start, (A start).AtMost Call.isRequest qr ∧ (A start).AtMost Call.isSign qs

/-- The adversary sees all of an instance but the honest parties' private outputs. -/
def shown (v : View Result) : View Bits :=
  ⟨v.messages, fun i => match v.status i with | .waiting => .waiting | .stopped => .stopped | .output r => .output r.1⟩

def outputs (v : View α) (i : Party) : Option α := match v.status i with | .output r => some r | _ => none

/-! ## The honest parties -/

inductive Need (C : Ctx) where
  | box (m : Move C)
  /-- a seed or a pair key, named by a label and its one or two honest holders -/
  | key (name : Static.KeyName (trio C))

abbrev Needs (C : Ctx) : Sig := ⟨Need C, fun | .box _ => View Result | .key _ => (trio C).Seed⟩

/-- Each name stands for an independent uniform key, drawn when it is first used. -/
def keys (C : Ctx) : (q : Need C) → Static.Keyring (trio C) → Prog (Boxes C) ((Needs C).R q × Static.Keyring (trio C))
  | .box m, s => .query m fun v => pure (v, s)
  | .key name, s => lazily (bits _) name s

structure Owner (C : Ctx) where
  k : C.Key
  pk : PK C.P
  share : Party → Vector C.K 3

structure Memory (C : Ctx) where
  /-- what each party has received from each instance -/
  output : Job → Party → Option Result := fun _ _ => none
  /-- the batches that an honest signer has started -/
  started : List (Batch × Bits) := []
  votes : List (trio C).Vote := []
  signed : C.Signed := []

namespace Scenario
variable (D : Scenario) (owner : Option (Owner D.C))

def holding (s : Memory D.C) (i : Party) : Option (Holding D.C) :=
  if D.corrupt = some i then none else
  match owner with
  | some o => some (o.pk, o.share i)
  | none => (s.output .keyGen i).bind (readKey D.C)

/-- The started batches once party `i` has joined this one, unless it is empty, exceeds the budget or has the helper sign. -/
def starting (started : List (Batch × Bits)) (b : Batch) (nonce : Bits) (i : Party) : Option (List (Batch × Bits)) :=
  let started := if i ∈ b.signers ∧ (b, nonce) ∉ started then (b, nonce) :: started else started
  if 1 ≤ b.size ∧ (started.map (·.1.size)).sum ≤ D.qp ∧ D.helper.all (· ∉ b.signers) then some started else none

/-- The `pk` and `chall₂` of an honest signer that has reached step P5. -/
def ready (s : Memory D.C) (ses : Session) (i : Party) : Option (PK D.C.P × D.C.Ch2) :=
  if i ∈ ses.batch.signers ∧ ses.index < ses.batch.size then
    (D.holding owner s i).bind fun h => (s.output ses.job i).bind fun r =>
      (readPub D.C D.H h.1 ses.batch.size r.1 ses.index).map fun pub => (h.1, pub.ch2)
  else none

def expand (pk : PK D.C.P) (ses : Session) (i : Party) : Prog (Needs D.C) (Coins (trio D.C)) :=
  .query (.key (D.seedLabel (ses.sid D.C), [i])) fun κ => pure (D.prf.coins κ (withHash D.H (D.C.label pk), ses.sid D.C, i))

def mask (pk : PK D.C.P) (r : (trio D.C).Request) (corruptKey : (trio D.C).Seed) (i j : Party) : Prog (Needs D.C) (trio D.C).Word :=
  let ij := (trio D.C).pair i j
  let under (key : (trio D.C).Seed) := pure (D.prf.mask key (withHash D.H (D.C.label pk), r, ij))
  if D.corrupt = some j then under corruptKey else .query (.key (D.pairLabel r.sid, [ij.1, ij.2])) under

def move (m : Move D.C) (s : Memory D.C) : Prog (Needs D.C) (View Bits × Memory D.C) :=
  .query (.box m) fun v => pure (shown v, { s with output := update s.output m.job (outputs v) })

/-- A second `join` of one party to one instance has no effect (`Net.join`). -/
def parties : (q : Call D.C) → Memory D.C → Prog (Needs D.C) ((Api D.C).R q × Memory D.C)
  | .join .keyGen i ident, s =>
    if D.corrupt = some i ∨ owner.isSome then pure (none, s) else do
    let r ← D.move { job := .keyGen, action := .join i ident [] } s
    pure (some r.1, r.2)
  | .join (.presign b nonce) i ident, s =>
    match D.holding owner s i, D.starting s.started b nonce i with
    | some (pk, share), some started => do
      let sessions ← mapList (fun j => D.expand pk ⟨b, nonce, j⟩ i) (if i ∈ b.signers then range b.size else [])
      let r ← D.move ⟨.presign b nonce, .join i ident (signerInput b i share sessions), pk⟩ { s with started }
      pure (some r.1, r.2)
    | _, _ => pure (none, s)
  | .send job j m, s => D.move { job, action := .send j m } s
  | .deliver job i j, s => D.move { job, action := .deliver i j } s
  | .round1 ses i Q msg key, s =>
    match D.ready owner s ses i with
    | none => pure (none, s)
    | some (pk, _) =>
      if ¬ Q[i] ∨ ¬ (trio D.C).isQuorum (ses.sid D.C) Q then pure (none, s) else do
      let r : (trio D.C).Request := ⟨ses.sid D.C, Q, withHash D.H (D.C.digest pk msg)⟩
      let coins ← D.expand pk ses i
      let masks ← mapList (D.mask pk r key i) (((trio D.C).members Q).filter (· ≠ i))
      pure (some (wordPart ses.batch ((trio D.C).round1 coins i Q r.mu masks)), { s with votes := ⟨r, i, msg⟩ :: s.votes })
  | .round2 ses i msg a m, s =>
    match D.ready owner s ses i with
    | none => pure (.refused, s)
    | some (pk, ch2) => do
      let mu := withHash D.H (D.C.digest pk msg)
      let coins ← D.expand pk ses i
      if m ≠ (trio D.C).mac coins a mu then pure (.badMac, s) else
      pure ((withHash D.H (D.C.challenge ch2 a mu)).elim .noCounter fun c => .pads c ((ses.batch.code D.C).release c.1 coins.pad), s)
  | .sign msg rho, s =>
    match owner with
    | none => pure (none, s)
    | some o =>
      let σ := withHash D.H (D.C.sign' o.k o.pk msg rho)
      pure (σ, { s with signed := (msg, σ) :: s.signed })

/-! ## The game -/

/-- `N(msg)` -/
def timesSigned (s : Memory D.C) (msg : Bits) : Nat :=
  (((trio D.C).complete D.corrupt.toList (s.votes.filter (·.msg = msg))).map (·.sid)).eraseDups.length + s.signed.countP (·.1 = msg)

/-- Single use holds, and there are more than `N(msg)` distinct signatures that are valid under the `pk` of some honest party.
Unless `strong`, `N(msg)` must be zero. -/
def wins (strong : Bool) (out : Bits × List Bits) (s : Memory D.C) : Bool :=
  (trio D.C).singleUse { corrupt := D.corrupt.toList, votes := s.votes } &&
  ((List.finRange 3).any fun i => (D.holding owner s i).any fun h => out.2.all fun σ => withHash D.H (D.C.verifyBits' h.1 out.1 σ)) &&
  decide out.2.Nodup && decide (D.timesSigned s out.1 < out.2.length) && (strong || D.timesSigned s out.1 == 0)

def drawOwner {S : Sig} : Prog S (Option (Owner D.C)) :=
  if D.dealt then do
    let key ← D.C.keyGen
    pure (some ⟨key.1, key.2, ← (trio D.C).deal ⟨key.1⟩⟩)
  else pure none

def told : Dealt D.C := owner.map fun o => (o.pk, D.corrupt.map o.share)

/-- Everything but the instances. -/
def experiment (strong : Bool) (A : Adversary D.C) : Prog (Boxes D.C) Bool := do
  let owner ← D.drawOwner
  let r ← ((A (D.told owner)).simulate (D.parties owner) {}).simulate (keys D.C) []
  pure (D.wins owner strong r.1.1 r.1.2)

/-- `Adv^ts-uf`, or `Adv^ts-suf` if `strong`. -/
def advantage (strong : Bool) (A : Adversary D.C) : Rat :=
  (((D.experiment strong A).simulate (realBoxes D) fun _ => {}).bind (.pure ·.1)).prob

end Scenario

/-! ## Counter mode under many keys (`ass:ctr`) -/

/-- Each query returns that many bits from the start of a new stream. -/
abbrev Streams : Sig := ⟨Nat, BitVec⟩

def ctrStreams {S : Sig} (counter : Nat → BitVec 128) (n : Nat) : Prog S (BitVec n) :=
  (bits 256).bind fun seed => .pure (bvOfFn n (ctrStream counter seed))

def advCtr (counter : Nat → BitVec 128) (η : Rat) (D' : Prog Streams Bool) : Rat :=
  max 0 ((D'.lift (S := Streams) (ctrStreams counter)).prob - (1 + η) * (D'.lift (S := Streams) bits).prob)

end Faest.Rep3.E2E
