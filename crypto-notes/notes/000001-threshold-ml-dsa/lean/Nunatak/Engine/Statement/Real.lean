import Nunatak.Engine.Statement.Batch
/-! # The protocol with its real preprocessing

This file puts the batch of `Statement.Batch` under the network and in front of the signing of `Statement.Protocol`. The
game is that of `Statement.Protocol` with its ideal preprocessing (the asks `batch`, `nonce` and `prepare`) replaced by the
engine: plans, requests, the dealer's answers, the signers' exchanges and their verdicts (specs/nunatak.md, section 4).

**Pair keys.** Each pair of parties holds a pair key, listed by the party that lacks it. If a party is corrupt, the adversary
names the two keys that it holds, after it has seen the public key, and the third is uniform. If none is corrupt, all three are
uniform and secret. A seed is the PRF `Fpr` under a pair key, at the name of a batch.

**A batch.** The honest party in role `E₁` of a plan starts a run: it checks the plan and draws its 32 fresh bytes. The honest
party in role `E₂` joins with its own. A signer takes a plan only if it is well formed and each old nonce that it names is one
that this signer kept from a batch that was *delivered* to it, under the same roles, and has not dropped (the rule of the
specification's round 1; its check that the nonce is unspent is left to signing and its check that the nonce is not busy is left out, see `RState.takes`, and
its refusal of a plan that names one old nonce at two places is left out too, see `Plan.Ok`). A signer runs the
exchange of its request once. The dealer answers any well-formed request in which it is the dealer and whose tags of both
signers hold, with its one message, and keeps nothing. A signer takes the dealer's part if its MAC holds and its tags decode, and each body of the other signer if
`Batch.Inputs.accepts` takes it; otherwise its run fails. A run that fails keeps no fresh nonce for later plans (its batch can still join signing, as below), and, if it
has sent a body, the old nonces that it names are dropped (as the code does). A run is *delivered* when the signer has sent its end and taken the other's.

**Links.** The dealer's parts travel padded under seeds `A` and `B` and with a MAC, as in the design. The link between two
honest signers is private and authenticated, in order: the adversary sees the shape of each body (which parts it holds, how
many halves) and chooses when the next one arrives (`relay`), and can neither read, change nor inject one. In the design this
link is the pad of each body under seed `C` at a name of the transcript, and the MAC on each body over the transcript; the
claim that the design's link is this one, with its PRF and MAC terms, is `Statement.Wire`'s (`Wire.Realizes`, proved). A body between an honest and
a corrupt signer travels plain, since the corrupt signer holds seed `C`. Each signer's end, a MAC under seed `C` over the
transcript with the digests, stays in the body.

**Into signing.** Once one honest signer has delivered a batch and every honest signer holds its part and has sent its end
(`RState.ready`; the other's run may have failed since), its records join the state of `Statement.Protocol`: the
batch with its keys (from the seeds) and the key tags that each signer took, its fresh nonces with their pieces (from the seeds)
and the rounding `g` that the signers computed, and its attempts with their pieces, their `η`, the `ŵ₁` that the signers
computed, their keys and the tags that each signer took. Signing then runs as in `Statement.Protocol`, whose link between two
honest signers is ideal; the design's MAC under seed `C` on it is not modelled here.

**What the model gives the adversary besides the design.** It delivers, drops, repeats and changes any message on the dealer's
links and between an honest and a corrupt signer, and asks the dealer on any request with any tags; the dealer reads the request's seeds before it tests them. It sees each
verdict: an honest run answers `none` when it fails. It may read the key of signing's link (`onlineKey`), which no party
of the model reads, for the tie to the code. It may make any run's link fail (`spoil`) and read a run's name and digests
when the other signer is corrupt (`view`). An honest signer also goes on where the specification refuses: it runs batches side by side, takes a plan that names
a busy nonce, checks its old nonces only when its run starts, and starts an attempt on a nonce that its batch in work names.

**What is not covered.** Key generation is ideal (`Statement.Protocol`'s). Corruption is static, and the adversary's queries
are classical. A signer whose state is copied or restored is outside the model, and so are the code's hedged fresh bytes. The
link between two honest signers is ideal here; that the design's pads and MAC on each body realize it is `Statement.Wire`'s
claim, proved apart. A failed run drops its old nonces for later plans, and does not mark them spent in signing,
where the specification does; an attempt on such a nonce that was prepared earlier goes on. The adversary's first stage calls
none of the engine's oracles. -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local bit)

variable (F : Field₂) (M : EtaMac)


/-- A pair key. -/
abbrev PairKey := B32
/-- The seeds of piece `K` under the given roles, by batch: the PRF `Fpr` under the key of the pair that holds it, which is
listed by the party that lacks it. -/
def seedOf (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (roles : Roles) (K : Piece) : Sid → Seed F M :=
  Fpr (key (roles (lacking K)))
/-- The kinds of slip (`engine`'s doc): two honest runs' fresh bytes meet; a name clashes; a hidden key meets another or a
forger's key; a part of the honest dealer that it did not give; a false coin; a delivery with a false relation of a corrupt
dealer's proof, or of a corrupt signer's. -/
inductive SlipKind | fresh | clash | key | part | coin | dealerRel | signerRel deriving DecidableEq
/-- An honest signer's run of one batch: its party and role, the plan, its own fresh bytes, the other signer's once known,
the request's name once formed, the roundings it kept of the plan's old nonces, its exchange, whether it was delivered, and
the digests of the dealer's proof that it holds once it took its part (the head of its transcript). -/
structure Run where
  (party : Party) (me : Signer) (plan : Plan) (own : B32) (other : Option B32) (sid : Option Sid)
  (gOld : ℕ → Vec 5 (ZMod 8)) (st : RunState F M) (done : Bool) (gs : Option (Fin 6 → B64))
/-- The run's request, once both fresh strings are known. -/
def Run.request (r : Run F M) : Option Request :=
  r.other.map fun o => if r.me = 0 then ⟨r.plan, r.own, o⟩ else ⟨r.plan, o, r.own⟩
/-- What the link of a run to the other signer reads: the batch's name, the run's role and plan, the digests that head its
transcript, the bodies that it sent and took, and whether it still takes bodies (it has not failed and is not delivered). -/
structure View where
  (sid : Sid) (me : Signer) (plan : Plan) (gs : Fin 6 → B64) (mine theirs : List (Body F)) (live : Bool)
/-- The view of a run's link, once the run has its name and its digests (it took its part). -/
def Run.view {F : Field₂} {M : EtaMac} (r : Run F M) : Option (View F) :=
  match r.sid, r.gs with
  | some sd, some gs => some ⟨sd, r.me, r.plan, gs, r.st.mine, r.st.theirs, !r.st.failed && !r.done⟩
  | _, _ => none
/-- A nonce that a party kept from a delivered batch: the party, the batch, the place, the roles and its rounding. -/
abbrev Kept := Party × Sid × ℕ × Roles × Vec 5 (ZMod 8)
/-- The engine's own state: the runs, the nonces that each party kept, those that it dropped, for each nonce that joined signing
its index there, and the batches that joined signing; and, for the proofs alone (no party reads them), the honest dealer's
answers, each name that the oracle gave with its request, each name that a plan read as an old batch's, the keys under which
the forger called the digest or the MAC, and the slips, by kind. The state of signing itself is apart (`Hook`). -/
structure RState where
  (runs : List (Run F M)) (kept : List Kept) (dropped : List (Party × Sid × ℕ)) (index : List ((Sid × ℕ) × ℕ))
  (settled : List Sid) (dealt : List (Request × Sid × (PartOne F M × B32) × (PartTwo F M × B32)))
  (names : List (Request × Sid)) (read : List Sid) (forgerKeys : List B32) (slips : List SlipKind)
/-- The empty state. -/
def RState.init : RState F M := ⟨[], [], [], [], [], [], [], [], [], []⟩
variable {F M}
/-- The keys under which the honest parties call the digest or the MAC, of the seed of piece `K` at its batch's own name: seed
`A`'s link key; seed `B`'s link key and salt; seed `C`'s key of the ends. -/
def keysOf (K : Piece) (v : Seed F M) : List B32 :=
  if K = 0 then [v.linkMac] else if K = 1 then [v.linkMac, v.salt] else [v.exchangeMac]
/-- The piece of the seed of the key that party `p` lacks, under the roles. -/
def pieceLackedBy (roles : Roles) (p : Party) : Piece := lackedBy (roles.symm p)
/-- Notes a slip: a point at which only a bad event lets a message through (`engine`'s guard). -/
def RState.slip (z : RState F M) (k : SlipKind) (bad : Prop) : RState F M := if bad then { z with slips := z.slips ++ [k] } else z
/-- A name that the oracle gives a request clashes: it is the name of another request, or a name that a plan read before
any request had it. -/
def RState.clash (z : RState F M) (rq : Request) (sd : Sid) : Prop :=
  (∃ x ∈ z.names, x.2 = sd ∧ x.1 ≠ rq) ∨ (sd ∈ z.read ∧ ∀ x ∈ z.names, x.2 ≠ sd)
/-- The index in signing of a nonce, by its batch and place. -/
def RState.indexOf (z : RState F M) (x : Sid × ℕ) : Option ℕ := (z.index.find? (·.1 = x)).map (·.2)
/-- Party `p` takes a plan: it is well formed, and each old nonce is one that `p` kept from a batch delivered to it under the
same roles and has not dropped. A nonce that `p` spent in signing stays takable here; signing's steps 1 and 2 refuse it, so
an attempt on it takes no message at `p` (a modelling choice: the design's signer also refuses it in round 1, a refusal that the
adversary can foresee from signing's answers). A nonce on which `p` serves an attempt is takable too, and signing may start an attempt at `p` on a nonce that
its batch in work names; the design refuses both, and the adversary can foresee these refusals too. -/
def RState.takes (z : RState F M) (p : Party) (plan : Plan) : Prop :=
  plan.Ok ∧ ∀ x ∈ plan.old, (∃ g, (p, x.1, x.2.val, plan.roles, g) ∈ z.kept) ∧ (p, x.1, x.2.val) ∉ z.dropped
/-- The rounding that `p` kept of the nonce at place `j` of the plan, if the place names an old nonce. -/
def RState.gOf (z : RState F M) (p : Party) (plan : Plan) (j : ℕ) : Vec 5 (ZMod 8) :=
  match plan.oldAt j with
  | none => 0
  | some x => ((z.kept.find? fun k => k.1 = p ∧ k.2.1 = x.1 ∧ k.2.2.1 = x.2.val).map (·.2.2.2.2)).getD 0

/-! ## The asks -/
variable (F M)
/-- The asks of the real game, besides the oracles. -/
inductive RAsk
  /-- The honest party in role `E₁` of the plan starts a run and shows its fresh bytes. -/
  | start (plan : Plan)
  /-- The honest party in role `E₂` of the plan starts a run on `E₁`'s bytes and shows its own, with its tag on the request. -/
  | join (plan : Plan) (n₁ : B32)
  /-- Run `r`, of `E₁`, takes `E₂`'s bytes, which fix its request, and shows its tag on the request. -/
  | adopt (r : ℕ) (n₂ : B32)
  /-- The honest dealer of the request answers it, if both signers' tags on it hold. -/
  | deal (rq : Request) (t₁ t₂ : B32)
  /-- Run `r` takes its part of the dealer's message, padded, with its MAC. -/
  | part (r : ℕ) (x : Part F M) (mac : B32)
  /-- Run `r` takes the next body of the other signer, which is corrupt. -/
  | body (r : ℕ) (b : Body F)
  /-- Run `r` takes the next body that the other signer, which is honest, sent (the link between two honest signers is
  private and authenticated, in order). -/
  | relay (r : ℕ)
  /-- A step of signing, as in `Statement.Protocol`; its asks of ideal preprocessing are refused. -/
  | sign (x : Protocol.Ask M)
  /-- Run `r`'s link to the other signer fails (bad bytes on the link, in the design): the run fails. -/
  | spoil (r : ℕ)
  /-- Shows the view of run `r`'s link: as it is if the other signer is corrupt (it knows the digests and the bodies), and else
  without the digests and with each body's shape, all of which the run showed before. -/
  | view (r : ℕ)
  /-- Shows the MAC key of signing's link of run `r`'s batch (seed `C`'s `onlineMac`), which no party of the model reads,
  since signing's link is ideal; the tie to the code makes and tests signing's MACs with it. -/
  | onlineKey (r : ℕ)
/-- The answers: the fresh bytes shown; a run's next body if it sends one (plain to a corrupt signer, its shape alone to an
honest one) and whether the run is now delivered, or `none` if it refuses or fails; the dealer's message; and signing's
answers. -/
abbrev RAsk.Reply : RAsk F M → Type
  | .start .. => Option B32
  | .join .. => Option (B32 × B32)
  | .adopt .. => Option B32
  | .onlineKey .. => Option B32
  | .spoil .. => Unit
  | .view .. => Option (View F)
  | .deal .. => Option ((PartOne F M × B32) × (PartTwo F M × B32))
  | .part .. | .body .. | .relay .. => Option (Option (Body F) × Bool)
  | .sign x => Protocol.Ask.Reply x
/-- A forger of the real game. Having seen `ρ` and `t`, it names the pieces of the key (as in `Statement.Protocol`) and the
pair keys, each listed by the party that lacks it, of which the game reads the two that a corrupt party holds. Then it runs
the network, with the world's oracles and the engine's. -/
structure Forger (W : World) where
  (σ : Type) (first : Key → W.Prog ((Party → ModPair) × (Party → PairKey) × σ))
  (rest : σ → Prog ((W.Q ⊕ Call F M) ⊕ RAsk F M) (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) (Bytes × Sig))

/-! ## The honest parties -/
section Host
variable {F M}
/-- A run has sent its end and taken the other's. -/
def RunState.delivered (st : RunState F M) : Prop := (st.mine.filterMap (·.fin)) ≠ [] ∧ (st.theirs.filterMap (·.fin)) ≠ []
/-- What the adversary sees of a body between two honest signers: its shape (which parts it holds and how many halves), with
every value zero. -/
def Body.shape (b : Body F) : Body F :=
  ⟨b.first.map (fun _ => 0), b.halves.map (fun _ => 0), b.coin.map (fun _ => 0), b.level.map (fun _ => 0), b.fin.map (fun _ => 0)⟩
/-- What the adversary sees of the link between two honest signers: no digests, and the shape of each body. -/
def View.hide (v : View F) : View F := { v with gs := 0, mine := v.mine.map Body.shape, theirs := v.theirs.map Body.shape }
namespace Inputs
variable (I : Inputs F M) (P : Part F M) (st : RunState F M)
/-- The signer sends its next body. -/
def send : Ask F M (Body F × RunState F M) := do
  let b ← I.nextBody P st
  pure (b, { st with mine := st.mine ++ [b] })
/-- The signer takes the other's next body if `accepts` does, and answers with its own next body, unless it had sent its end
already. It answers `none` and fails if a check fails, or if it would send an empty body while it is not delivered. -/
def take (b : Body F) : Ask F M (Option (Option (Body F) × Bool) × RunState F M) := do
  if ← I.accepts P st b then
    let st := { st with theirs := st.theirs ++ [b] }
    if (st.mine.filterMap (·.fin)) ≠ [] then pure (some (none, decide st.delivered), st)
    else do
      let (out, st') ← I.send P st
      -- A signer that has nothing to send while it is not delivered fails.
      if out = ⟨none, [], none, none, none⟩ ∧ ¬ st'.delivered then pure (none, { st with failed := true })
      else pure (some (some out, decide st'.delivered), st')
  else pure (none, { st with failed := true })
end Inputs
variable (F M)
/-- The engine's oracles, answered with uniform values. -/
def ν : (x : Call F M) → PMF (Call.Reply F M x)
  | .sid .. => unif Sid | .coin .. => unif (Weights F × F.Point) | .weights .. => unif (Weights F)
  | .digest .. => unif B64 | .mac .. => unif B32
/-- The inputs of run `r` once its request `rq` has the name `sd`, from the matrix and the seeds of each piece. -/
def Run.inputs (A : Mat) (r : Run F M) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) : Inputs F M :=
  ⟨A, rq, sd, r.me, seed (pieceOf r.me), seed 2, r.gOld⟩
/-- A run's part with its own tags for signing, decoded from their words: key tags and attempt tags, if every coefficient is
below `q`. -/
def Part.tags (P : Part F M) : Option ((Fin 256 → Tag) × (Fin cap → AttemptTags M)) :=
  let w : (Fin 256 → TagWords) × (Fin cap → AttemptWords M) := match P with
    | .inl p => (p.2.2.2.1, p.2.2.2.2) | .inr p => (p.2.2.2.2.1, p.2.2.2.2.2)
  if h : (∀ k, (decodeTag (w.1 k)).isSome) ∧ ∀ a, (decodeAttempt (w.2 a)).isSome then
    some (fun k => (decodeTag (w.1 k)).get (h.1 k), fun a => (decodeAttempt (w.2 a)).get (h.2 a))
  else none
/-- The piece of the verifier of signer `i`'s values: `B` for `E₁`'s, `A` for `E₂`'s. -/
def verifierPiece (i : Signer) : Piece := pieceOf (1 - i)
/-- What the engine leaves to its surroundings, over a state `σ` and programs with calls `Q`: how the world's and the engine's
oracles are answered (`ora`), the keys of the hidden seeds read so far, their salts and MAC keys (`hiddenKeys`, for the
proofs' slips; `Hook.real` reports none, so `game` notes no slip on keys), where the seed of the key that a party lacks is read at a name, the name of a request that it
names or an old name (`src`), how a
step of signing is answered (`sign`), and what happens
when a batch joins signing (`settle`, given the seeds of each piece; it gives the indices in signing of the batch's fresh
nonces). The game takes `Hook.real`; the simulator of
`Statement.Sim` takes its own. -/
structure Hook (W : World) (Q : Type) (R : Q → Type) (σ : Type) where
  ora : (y : W.Q ⊕ Call F M) → σ → Prog Q R (Two W.R (Call.Reply F M) y × σ)
  hiddenKeys : σ → List B32
  src : Party → Option Request → Sid → σ → Prog Q R (Seed F M × σ)
  sign : (x : Protocol.Ask M) → σ → Prog Q R (Protocol.Ask.Reply x × σ)
  settle : (Piece → Sid → Seed F M) → Request → Sid → RState F M → σ → Prog Q R (σ × List ℕ)
end Host

/-! ## Slips -/
section Guard
variable {F M}
/-- The pairs whose keys the adversary lacks: the one that `P*` lacks if it is corrupt, and all three if none is. -/
def hiddenKey (c : Corruption) (p : Party) : Prop := c.active = true → p = c.party
/-- Some relation of a proof fails, on the tables of its first and second verifiers: for a lane and a relation, the sum of its
products and linear parts is not zero. -/
def FalseRel (t₁ t₂ : List ℕ × (ℕ → Bit) × (ℕ → Bit)) : Prop :=
  let pr := t₁.1; let ns := pr.sum; let nr := pr.length
  ∃ x < 16, ∃ j < nr,
    (∑ t ∈ range (pr.getD j 0), t₁.2.1 (x * ns + (pr.take j).sum + t) * t₂.2.1 (x * ns + (pr.take j).sum + t)) +
      t₁.2.2 (x * nr + j) + t₂.2.2 (x * nr + j) ≠ 0
/-- At the delivery of run `r` of batch `rq`, with the seeds of each piece: a relation of the dealer's proof fails, the dealer
being corrupt, on the tables of the two honest signers' runs. -/
def falseDealerAt (c : Corruption) (A : Mat) (z : RState F M) (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid)
    (r : Run F M) (P : Part F M) : Prop :=
  let I := Run.inputs F M A r rq sd seed
  c.At rq.plan.roles 0 ∧ ∃ r' ∈ z.runs, r'.me ≠ r.me ∧ r'.sid = some sd ∧ ∃ P' ∈ r'.st.part,
    let I' := Run.inputs F M A r' rq sd seed
    if r.me = 0 then FalseRel (I.dealerTables P r.st) (I'.dealerTables P' r'.st)
    else FalseRel (I'.dealerTables P' r'.st) (I.dealerTables P r.st)
/-- At the delivery of run `r`: a relation of the other signer's proof fails, that signer being corrupt, on the honest dealer's
tables (from the seeds) and this run's. -/
def falseSignerAt (c : Corruption) (A : Mat) (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (r : Run F M) :
    Prop :=
  let I := Run.inputs F M A r rq sd seed
  c.At rq.plan.roles (roleOf I.other) ∧
    FalseRel (batchTables rq fun s k c => Engine.Adder.signerRel₁ s.shape I.other
        (localAtDealer A rq sd (seed 0) (seed 1) I.other s k c))
      (I.secondTables r.st I.other)
end Guard

section Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F M} {W : World} {Q : Type} {R : Q → Type} {σ : Type} (h : Hook F M W Q R σ)
/-- An engine program with its oracle calls answered by the hook. -/
def Hook.run {α : Type} (p : Ask F M α) (s : σ) : Prog Q R (α × σ) := p.serve (fun y s => h.ora (Sum.inr y) s) s
/-- The seeds of the key that party `p` lacks, at the name of a request and at the names of its old nonces, as a function of
the name (the request's own seed at any other name, which no party reads). -/
def Hook.fetch (p : Party) (rq : Request) (sd : Sid) (s : σ) : Prog Q R ((Sid → Seed F M) × σ) := do
  let (here, s) ← h.src p (some rq) sd s
  let (olds, s) ← rq.plan.old.foldlM (fun (acc : List (Sid × Seed F M) × σ) x => do
    let (v, s) ← h.src p none x.1 acc.2
    pure (acc.1 ++ [(x.1, v)], s)) ([], s)
  pure (fun s' => if s' = sd then here else ((olds.find? (·.1 = s')).map (·.2)).getD here, s)
/-- The seeds of each piece for a request, under its roles. -/
def Hook.seeds (rq : Request) (sd : Sid) (s : σ) : Prog Q R ((Piece → Sid → Seed F M) × σ) := do
  let (s0, s) ← h.fetch (rq.plan.roles (lacking 0)) rq sd s
  let (s1, s) ← h.fetch (rq.plan.roles (lacking 1)) rq sd s
  let (s2, s) ← h.fetch (rq.plan.roles (lacking 2)) rq sd s
  pure (![s0, s1, s2], s)
/-- A failed run of party `p` drops the old nonces that its plan names, for `p`. -/
def RState.drop (z : RState F M) (p : Party) (plan : Plan) : RState F M :=
  { z with dropped := z.dropped ++ plan.old.map fun x => (p, x.1, x.2.val) }
/-- Party `p`'s run `r` is delivered: it keeps the fresh nonces with the roundings that it computed. -/
def RState.keep (z : RState F M) (r : Run F M) (I : Inputs F M) : RState F M :=
  { z with kept := z.kept ++ (List.range r.plan.fresh).map fun k => (r.party, I.sid, k, r.plan.roles, I.gFresh r.st (toCap k)) }
/-- Replaces run `i`. -/
def RState.setRun (z : RState F M) (i : ℕ) (r : Run F M) : RState F M := { z with runs := z.runs.set i r }
/-- Run `i` (which is `r`) fails; it drops its plan's old nonces if it has sent a body, as the code does. -/
def RState.failRun (z : RState F M) (i : ℕ) (r : Run F M) : RState F M :=
  let z := z.setRun i { r with st := { r.st with failed := true } }
  if r.st.mine = [] then z else z.drop r.party r.plan
/-- Batch `sd` joins signing once an honest signer has delivered it and each honest signer holds its part and has sent its
end (whether it failed since or not), as the code lets a signer sign once its own run is delivered; a signer that has not
delivered the batch serves it in signing here as one that has delivered it, where the design's signer refuses (the tie's relay makes this refusal). The batch has not joined yet. -/
def RState.ready (c : Corruption) (z : RState F M) (rq : Request) (sd : Sid) : Prop :=
  sd ∉ z.settled ∧
  (∃ r ∈ z.runs, r.sid = some sd ∧ r.done) ∧
  ∀ i : Signer, ¬ c.At rq.plan.roles (roleOf i) →
    ∃ r ∈ z.runs, r.me = i ∧ r.sid = some sd ∧ r.party = rq.plan.roles (roleOf i) ∧ r.st.part.isSome ∧
      (r.st.mine.filterMap (·.fin)) ≠ []
/-- A batch joins signing: the engine notes the indices in signing of its fresh nonces. -/
def RState.join (z : RState F M) (rq : Request) (sd : Sid) (idx : List ℕ) : RState F M :=
  { z with index := z.index ++ (List.range rq.plan.fresh).zipWith (fun k i => ((sd, k), i)) idx, settled := z.settled ++ [sd] }
/-- A plan reads its old names. -/
def RState.reads (z : RState F M) (plan : Plan) : RState F M := { z with read := z.read ++ plan.old.map (·.1) }
/-- The oracle gave request `rq` the name `sd`, whoever asked: the engine notes the names that its plan reads if the plan is
well formed (no party runs or deals another), then a slip if the name clashes, and notes the name. -/
def RState.named (z : RState F M) (rq : Request) (sd : Sid) : RState F M :=
  let z := if rq.plan.Ok then z.reads rq.plan else z
  { z.slip .clash (z.clash rq sd) with names := z.names ++ [(rq, sd)] }
/-- A slip if a key that the honest parties use of a hidden seed read so far at its own name is one under which the forger
called the digest or the MAC, or such a key of a seed that the forger holds, or if two such keys are equal. -/
def RState.keyCheck (z : RState F M) (hid : List B32) : RState F M := z.slip .key ((∃ k ∈ z.forgerKeys, k ∈ hid) ∨ ¬ hid.Nodup)
/-- The keys that the honest parties use of the seeds that the forger holds, at the request's own name, join those under which
the forger may call. -/
def RState.known (z : RState F M) (c : Corruption) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) : RState F M :=
  let ks (K : Piece) : List B32 := if hiddenKey c (rq.plan.roles (lacking K)) then [] else keysOf K (seed K sd)
  { z with forgerKeys := z.forgerKeys ++ ks 0 ++ ks 1 ++ ks 2 }

/-- The seeds of each piece for a request, with the engine's notes at the read: the keys of the seeds that the forger holds join
its keys, and a slip if a hidden key read so far meets another or one of the forger's. -/
def Hook.seedsZ (c : Corruption) (rq : Request) (sd : Sid) (z : RState F M) (s : σ) :
    Prog Q R ((Piece → Sid → Seed F M) × RState F M × σ) := do
  let (seed, s) ← h.seeds rq sd s
  pure (seed, (z.known c rq sd seed).keyCheck (h.hiddenKeys s), s)
/-- What the adversary sees of a body that a run sends: the body itself if the other signer is corrupt, else its shape. -/
def RState.seen (_z : RState F M) (c : Corruption) (rq : Request) (I : Inputs F M) (b : Body F) : Body F :=
  if c.At rq.plan.roles (roleOf I.other) then b else b.shape
/-- Run `i` (which is `r`) takes the other signer's next body `b`: a slip if it holds a false coin of the run's own proof, or
if the run is then delivered with a false relation of a corrupt prover; a run that is delivered keeps its fresh nonces, and
the batch joins signing through the hook once it is `ready`. -/
def RState.takeBody (z : RState F M) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i : ℕ) (r : Run F M)
    (b : Body F) (s : σ) : Prog Q R (Option (Option (Body F) × Bool) × (RState F M × σ)) :=
  match r.request, r.sid, r.st.part with
  | some rq, some sd, some P =>
    if ¬ r.st.failed ∧ ¬ r.done then do
      let (seed, z, s) ← h.seedsZ c rq sd z s
      let I := Run.inputs F M A r rq sd seed
      let trueCoin : Prop := ∀ x ∈ b.coin,
        x.1 = shown ((seed (pieceOf I.other) sd).coins I.me) ⟨(Inputs.coinsIn r.st).length % 5, Nat.mod_lt _ (by norm_num)⟩
      let ((out, st), s) ← h.run (I.take P r.st b) s
      let z := ((z.slip .coin (out.isSome ∧ ¬ trueCoin)).slip .dealerRel
        (st.delivered ∧ falseDealerAt c A z seed rq sd { r with st := st } P)).slip .signerRel
        (st.delivered ∧ falseSignerAt c A seed rq sd { r with st := st })
      let r' := { r with st := st, done := decide (st.delivered ∧ ¬ st.failed) }
      let z' := z.setRun i r'
      match out with
      | none => pure (none, (if r.st.mine = [] then z' else z'.drop r.party r.plan, s))
      | some o =>
        let o := (o.1.map (z.seen c rq I), o.2)
        if st.delivered then
          let z' := z'.keep r' I
          if z'.ready c rq sd then do
            let (s, idx) ← h.settle seed rq sd z' s
            pure (some o, (z'.join rq sd idx, s))
          else pure (some o, (z', s))
        else pure (some o, (z', s))
    else pure (none, (z, s))
  | _, _, _ => pure (none, (z, s))
/-- **The honest parties and the engine**, over a hook, with the matrix `A`, the corruption `c` and the pieces of the key
that the honest dealer reads. Each ask as the file's doc says. A run that fails drops its plan's old nonces if it has sent a
body (the specification's `E₁` also drops them when round 1 gets no answer or one of another length, which no ask here does); a run that is delivered keeps its
fresh nonces, and the batch joins signing through the hook once it is `ready`. Signing's end of a
session (`abandon`) goes to signing alone, as the code's `end_session` does; the code's call `abandon` also ends the batch in work.

The engine notes a *slip* at each point where only a bad event lets something through: two honest runs draw the same fresh
bytes; the oracle gives a request a name that another request has, or that a plan read before any request had it; the
forger calls the digest or the MAC under a key of a hidden seed (whichever comes first, the call or the seed), or such a key equals another or a key of a seed
that the forger holds; a signer takes
a part of the honest dealer that the dealer did not give, or
a coin of its own proof that is not its seed's; or a run is delivered with a false relation of a corrupt prover. (A body of
an honest signer travels on a private, authenticated link in order, `relay`, so no slip is needed for it.) No party reads
the slips; the claim pays for the runs that have one by the chance of a slip in the game with random seeds. -/
def engine (A : Mat) (c : Corruption) (piece : Party → ModPair) : (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) → RState F M × σ →
    Prog Q R (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M) x × (RState F M × σ))
  | .inl y, (z, s) => do
    let (r, s) ← h.ora y s
    let z := match y, r with
      | .inr (.sid rq), sd => z.named rq sd
      | .inr (.digest salt _ _), _ => { z with forgerKeys := z.forgerKeys ++ [salt] }
      | .inr (.mac k _), _ => { z with forgerKeys := z.forgerKeys ++ [k] }
      | _, _ => z
    pure (r, (z.keyCheck (h.hiddenKeys s), s))
  | .inr (.start plan), (z, s) =>
    let p := plan.roles 1
    if ¬ c.At plan.roles 1 ∧ z.takes p plan then do
      let n ← sample (unif B32)
      let z := (z.slip .fresh (∃ r ∈ z.runs, r.own = n)).reads plan
      pure (some n, ({ z with runs := z.runs ++ [⟨p, 0, plan, n, none, none, z.gOf p plan, ⟨none, [], [], false⟩, false, none⟩] }, s))
    else pure (none, (z, s))
  | .inr (.join plan n₁), (z, s) =>
    let p := plan.roles 2
    if ¬ c.At plan.roles 2 ∧ z.takes p plan then do
      let n ← sample (unif B32)
      let (sd, s) ← h.ora (.inr (.sid ⟨plan, n₁, n⟩)) s
      let z := (z.slip .fresh (∃ r ∈ z.runs, r.own = n)).named ⟨plan, n₁, n⟩ sd
      let (seed, z, s) ← h.seedsZ c ⟨plan, n₁, n⟩ sd z s
      pure (some (n, (seed 1 sd).requestTag 1),
        ({ z with runs := z.runs ++ [⟨p, 1, plan, n, some n₁, some sd, z.gOf p plan, ⟨none, [], [], false⟩, false, none⟩] }, s))
    else pure (none, (z, s))
  | .inr (.adopt i n₂), (z, s) =>
    match z.runs[i]? with
    | some r => if r.me = 0 ∧ r.other = none then do
        let (sd, s) ← h.ora (.inr (.sid ⟨r.plan, r.own, n₂⟩)) s
        let z := z.named ⟨r.plan, r.own, n₂⟩ sd
        let (seed, z, s) ← h.seedsZ c ⟨r.plan, r.own, n₂⟩ sd z s
        pure (some ((seed 0 sd).requestTag 0), (z.setRun i { r with other := some n₂, sid := some sd }, s))
      else pure (none, (z, s))
    | none => pure (none, (z, s))
  | .inr (.deal rq t₁ t₂), (z, s) =>
    if ¬ c.At rq.plan.roles 0 ∧ rq.plan.Ok then do
      let (sd, s) ← h.ora (.inr (.sid rq)) s
      let z := z.named rq sd
      let (seed, z, s) ← h.seedsZ c rq sd z s
      if t₁ = (seed 0 sd).requestTag 0 ∧ t₂ = (seed 1 sd).requestTag 1 then do
        let (out, s) ← h.run (dealer A rq sd (seed 0) (seed 1) (keyPieceAt piece rq.plan.roles 0)
          (keyPieceAt piece rq.plan.roles 1)) s
        pure (some out, ({ z with dealt := z.dealt ++ [(rq, sd, out)] }, s))
      else pure (none, (z, s))
    else pure (none, (z, s))
  | .inr (.part i x mac), (z, s) =>
    match z.runs[i]? with
    | some r =>
      match r.request, r.sid with
      | some rq, some sd =>
        let form : Prop := match x with | .inl _ => r.me = 0 | .inr _ => r.me = 1
        if r.st.part = none ∧ ¬ r.st.failed ∧ form then do
          let (seed, z, s) ← h.seedsZ c rq sd z s
          let I := Run.inputs F M A r rq sd seed
          -- The signer reads just the bytes that the plan has.
          let x : Part F M := match x with | .inl p => .inl (p.restrict rq) | .inr p => .inr (p.restrict rq)
          let (mac', s) ← h.run (ask' (.mac (I.seedD sd).linkMac (match x with | .inl p => .one p | .inr p => .two p))) s
          let given : Prop := ¬ c.At rq.plan.roles 0 → ∃ d ∈ z.dealt, d.1 = rq ∧ d.2.1 = sd ∧
            (match x with | .inl p => d.2.2.1 = (p, mac) | .inr p => d.2.2.2 = (p, mac))
          let z := z.slip .part (mac = mac' ∧ ¬ given)
          let P : Part F M := match x with
            | .inl p => .inl ((p - (I.seedD sd).padOne).restrict rq)
            | .inr p => .inr ((p - (I.seedD sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq)
          -- The signer decodes its tags after the pad comes off, and refuses a coefficient not below q.
          if mac = mac' ∧ (Part.tags F M P).isSome then do
            let st := { r.st with part := some P }
            let (gs, s) ← h.run (I.digests P) s
            let r := { r with st := st, gs := some gs }
            if r.me = 0 then do
              let ((out, st), s) ← h.run (I.send P st) s
              pure (some (some (z.seen c rq I out), false), (z.setRun i { r with st := st }, s))
            else pure (some (none, false), (z.setRun i r, s))
          else pure (none, (z.setRun i { r with st := { r.st with failed := true } }, s))
        else pure (none, (z, s))
      | _, _ => pure (none, (z, s))
    | none => pure (none, (z, s))
  | .inr (.body i b), (z, s) =>
    match z.runs[i]? with
    | some r =>
      match r.request with
      | some rq => if c.At rq.plan.roles (roleOf (1 - r.me)) then z.takeBody h A c piece i r b s else pure (none, (z, s))
      | none => pure (none, (z, s))
    | none => pure (none, (z, s))
  | .inr (.relay i), (z, s) =>
    match z.runs[i]? with
    | some r =>
      match r.request, r.sid with
      | some rq, some sd =>
        if c.At rq.plan.roles (roleOf (1 - r.me)) then pure (none, (z, s)) else
        match z.runs.find? fun r' => r'.me = 1 - r.me ∧ r'.sid = some sd with
        | some r' =>
          match r'.st.mine[r.st.theirs.length]? with
          | some b =>
            -- The body's MAC reads the transcript, whose head is the digests: other digests fail the run.
            if r'.gs = r.gs then z.takeBody h A c piece i r b s
            else pure (none, (z.failRun i r, s))
          | none => pure (none, (z, s))
        | none => pure (none, (z, s))
      | _, _ => pure (none, (z, s))
    | none => pure (none, (z, s))
  | .inr (.sign (.batch ..)), (z, s) => pure (none, (z, s))
  | .inr (.sign (.nonce ..)), (z, s) => pure (none, (z, s))
  | .inr (.sign (.prepare ..)), (z, s) => pure (none, (z, s))
  | .inr (.sign x), (z, s) => (fun r => (r.1, (z, r.2))) <$> h.sign x s
  | .inr (.spoil i), (z, s) =>
    match z.runs[i]? with
    | some r =>
      if r.st.part.isSome ∧ ¬ r.st.failed ∧ ¬ r.done then
        pure ((), (z.failRun i r, s))
      else pure ((), (z, s))
    | none => pure ((), (z, s))
  | .inr (.view i), (z, s) =>
    pure ((z.runs[i]?.bind Run.view).map fun v => if c.At v.plan.roles (roleOf (1 - v.me)) then v else v.hide, (z, s))
  | .inr (.onlineKey i), (z, s) =>
    match z.runs[i]? with
    | some r =>
      match r.request, r.sid with
      | some rq, some sd => do
        let (seed, z, s) ← h.seedsZ c rq sd z s
        pure (some (seed 2 sd).onlineMac, (z, s))
      | _, _ => pure (none, (z, s))
    | none => pure (none, (z, s))
end Engine

/-! ## The real hook and the game -/
section Game
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F M}
variable [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
/-- A program of the world and of the engine's oracles. -/
abbrev HostProg := Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M))
/-- The records of a batch that joins signing, in the real game: the batch with the keys of its seeds and the key tags that
each honest signer took (a corrupt signer's are the true ones, from the honest dealer); its fresh nonces with their three
pieces and the rounding `g` that a delivered honest signer computed (`E₁` if it delivered, else `E₂`); its attempts, each on its
nonce (fresh, or old by its index), with their pieces, `η_A` and `η_B`, the `ŵ₁` that that signer computed, the
one-time keys of the verifiers' seeds and the tags that each honest signer took. -/
def records (seedP : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (z : RState F M) (st : Protocol.State M) :
    Protocol.State M × List ℕ :=
  let roles := rq.plan.roles
  let honest (i : Signer) : Prop := ¬ c.At roles (roleOf i)
  let runOf (i : Signer) := z.runs.find? fun r => r.me = i ∧ r.sid = some sd ∧ r.party = roles (roleOf i)
  let seed (K : Piece) := seedP K sd
  match ((runOf 0).filter fun r => honest 0 ∧ r.done).orElse fun _ => (runOf 1).filter fun r => honest 1 ∧ r.done with
  | none => (st, [])
  | some r =>
    let I := Run.inputs F M a.2 r rq sd seedP
    let partOf (i : Signer) := ((runOf i).bind (·.st.part)).bind (Part.tags F M)
    let bkey (i : Signer) := (seed (verifierPiece i)).batchKey
    let b : Protocol.BatchRec := ⟨roles, bkey, (fun i => match partOf i with
      | some t => if honest i then t.1 else keyTags (bkey i) (keyPieceAt piece roles (pieceOf i))
      | none => keyTags (bkey i) (keyPieceAt piece roles (pieceOf i)))⟩
    let base := st.nonces.length
    let fresh : List Protocol.NonceRec := (List.range rq.plan.fresh).map fun k =>
      ⟨roles, fun K => (seed K).nonce (toCap k), I.gFresh r.st (toCap k), fun _ => none, fun _ => false⟩
    let nonces := st.nonces ++ fresh
    let attempt (t : ℕ) : Protocol.AttemptRec M :=
      let j := rq.plan.placeOf t
      let idx := if j < rq.plan.fresh then base + j else ((rq.plan.oldAt j).bind fun x => z.indexOf (x.1, x.2.val)).getD 0
      let n := nonces.getD idx ⟨roles, 0, 0, fun _ => none, fun _ => false⟩
      let P (K : Piece) := (seed K).attempt (toCap t)
      let eta (i : Signer) := (seed (pieceOf i)).eta (toCap t)
      let akey (i : Signer) := (seed (verifierPiece i)).attemptKey (toCap t)
      let trueTag (i : Signer) := attemptTags (bkey i).1 (akey i)
        (xi (n.X (pieceOf i)), xi' a.2 n.g (pieceOf i) (n.X (pieceOf i)) (P (pieceOf i))) (eta i)
      ⟨b, idx, P, eta, I.w1Hat r.st (toCap t), akey, (fun i => match partOf i with
        | some tg => if honest i then tg.2 (toCap t) else trueTag i
        | none => trueTag i), fun _ => none, fun _ => none, none, none, none, none, none, false⟩
    (⟨st.batches ++ [b], nonces, st.attempts ++ (List.range rq.plan.attempts.length).map attempt, st.log⟩,
      (List.range rq.plan.fresh).map (base + ·))
/-- **The real hook.** Oracles go to the world and to the engine's random oracles; a seed is the PRF `Fpr` under the key that
the party lacks; signing is `Statement.Protocol`'s on its state; a batch joins it by `records`. Its `hiddenKeys` is empty, so the real game notes no slip on keys. -/
def Hook.real (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) :
    Hook F M W (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (Protocol.State M) where
  ora y st := (·, st) <$> call y
  hiddenKeys _ := []
  src p _ sd st := pure (Fpr (key p) sd, st)
  sign x st := (Protocol.parties W c a s piece (.inr x) st).via fun y => call (Sum.inl y)
  settle seedP rq sd z st := pure (records c a piece seedP rq sd z st)
/-- **The real game**, as a program of the world and of the engine's oracles (`game` answers the latter as random oracles).
Key generation draws a stock key and shows `ρ` and `t` (as in `Statement.Protocol`), the adversary names the two pieces that `P*` holds, corrupt or not (the
third is the key less these), and the
pair keys that a corrupt party holds, and the other pair keys are uniform. The forger wins as in `Statement.Protocol.game`: with a
signature that the stock verifier accepts on a message that is not signed (ordinary) or with a signature that no opened
attempt gave (strong). A run in which a slip came counts as won too (`Statement.Sim.Bad`, with no slip on keys over `Hook.real`), since after a slip the model
need not follow the code; the claims pay for such runs by the chance of a slip. -/
def gameBody (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (B : Forger F M W) :
    Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) Prop := do
  let a ← (W.matrix).via fun y => call (Sum.inl y); let s ← sample Stock.key
  let (named, keys, x) ← (B.first (a, image a.2 s)).via fun y => call (Sum.inl y)
  let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
  let k ← sample (unif (Party → PairKey))
  let key : Party → PairKey := if c.active then fun p => if p = c.party then k p else keys p else k
  let ((m, σ), (z, st)) ← (B.rest x).serve (engine (Hook.real W c a s piece Fpr key) a.2 c piece)
    (RState.init F M, (⟨[], [], [], []⟩ : Protocol.State M))
  let ok ← (accepts W.hash 55 (.of a (image a.2 s)) m σ).via fun y => call (Sum.inl y)
  pure ((ok ∧ if strong then (m, some σ) ∉ st.log else m ∉ st.log.map Prod.fst) ∨ z.slips ≠ [])
/-- **The real game**, with the engine's oracles random. -/
def game (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (B : Forger F M W) : W.Prog Prop := aside (ν F M) (gameBody W c Fpr strong B)
end Game
end Nunatak.Engine
