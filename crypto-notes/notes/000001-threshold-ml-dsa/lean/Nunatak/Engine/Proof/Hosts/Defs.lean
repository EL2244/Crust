import Nunatak.Engine.Statement.Sim
import Nunatak.Engine.Proof.Laws.Statement
import Common.Tools.Law
import LowerBounds.Exact.Proof.Law
/-! # The engine with its operations apart, and the hosts that the proof compares

The proof that the engine realizes the ideal preprocessing compares runs of one forger under several hosts. The forger's
first stage (the matrix, the stock key, the named pieces and the named pair keys) is run alike in every game, and the world is
plain, so each game's second stage is one run of the forger under one host with a state. This file fixes those hosts.

**The engine with its operations apart.** The hosts differ only in a few operations of the engine: how the forger's oracle
calls are answered, how an honest signer's request gets its name, how the seeds of a request are read, how the honest dealer
answers, how a signer takes the dealer's part and the other signer's bodies, and how a step of signing is answered. `Ops`
lists these, and `engineWith` runs the engine over them: the steps that start a run, join it, adopt the second signer's bytes,
route a body to its run, fail a run on a spoiled link or on other digests, show a run's name and digests to a corrupt
other signer, refuse the asks of ideal preprocessing and show the key of signing's link are written once.
`Ops.ofHook` gives the operations of `Statement.Real.engine` over a hook, and the engine is `engineWith` over them.

**The hosts.** All are laws of one step in the world with a fixed hash and a fixed ExpandA:

* the real engine with random seeds (`hostRandom`), whose oracles are random and drawn as they are read, as `randGame` runs it;
* the engine over the planted hook (`hostPlanted`), whose asks the ideal preprocessing and signing answer, as
  `Protocol.game` runs the simulator;
* the real engine with random seeds where a batch joins signing through a given kernel (`hostKernel`), in place of the records
  that the signers computed.

**Live runs.** A state is *live* if the engine has noted no slip. The claims compare two hosts on live runs alone: every test
of the forger's result, of the log of signing and of the count of slips that is zero once a slip is noted has one mean under
both (`SameLive`). The main claim (`LiveAgree`) says that the real engine with random seeds and the engine over the planted
hook agree on live runs. `KeepAgree` says that the real engine agrees on live runs with the engine in which a batch joins
signing with the records that the seeds' own values give (`keep`). -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

/-! ## The engine over its operations -/
section Ops
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable (F : Field₂) (M : EtaMac) (W : World) (Q : Type) (R : Q → Type) (σ : Type)
/-- The operations of the engine that a host may change, over the engine's own state and a state `σ` of the host:

* `ora`, the forger's call of an oracle;
* `sid`, the name of an honest signer's request, which the oracle gives;
* `seeds`, the seeds of each piece for a request, with the engine's notes at the read;
* `deal`, the honest dealer's answer to a request with the two signers' tags on it (called only when the dealer is honest
  and the plan is well formed);
* `part`, a run's taking of the dealer's part (called only for a run with a name that has taken no part and has not failed,
  and only for the part of its role);
* `take`, a run's taking of the other signer's next body (from a corrupt signer, or from the honest signer's run over the
  private link);
* `sign`, a step of signing other than the asks of ideal preprocessing, which leaves the engine's state as it is. -/
structure Ops where
  ora : (y : W.Q ⊕ Call F M) → RState F M × σ → Prog Q R (Two W.R (Call.Reply F M) y × (RState F M × σ))
  sid : Request → RState F M × σ → Prog Q R (Sid × σ)
  seeds : Request → Sid → RState F M × σ → Prog Q R ((Piece → Sid → Seed F M) × RState F M × σ)
  deal : Request → B32 → B32 → RState F M × σ →
    Prog Q R (Option ((PartOne F M × B32) × (PartTwo F M × B32)) × (RState F M × σ))
  part : ℕ → Run F M → Request → Sid → Part F M → B32 → RState F M × σ →
    Prog Q R (Option (Option (Body F) × Bool) × (RState F M × σ))
  take : ℕ → Run F M → Body F → RState F M × σ → Prog Q R (Option (Option (Body F) × Bool) × (RState F M × σ))
  sign : (x : Protocol.Ask M) → RState F M × σ → Prog Q R (Protocol.Ask.Reply x × σ)
variable {F M W Q R σ}
/-- **The engine over its operations.** Each ask as in `Statement.Real.engine`, with the operations of `o` in place of the
hook's oracle, the read of seeds, the dealer, the taking of a part, the taking of a body and signing. -/
def engineWith (c : Corruption) (o : Ops F M W Q R σ) : (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) → RState F M × σ →
    Prog Q R (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M) x × (RState F M × σ))
  | .inl y, u => o.ora y u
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
      let (sd, s) ← o.sid ⟨plan, n₁, n⟩ (z, s)
      let z := (z.slip .fresh (∃ r ∈ z.runs, r.own = n)).named ⟨plan, n₁, n⟩ sd
      let (seed, z, s) ← o.seeds ⟨plan, n₁, n⟩ sd (z, s)
      pure (some (n, (seed 1 sd).requestTag 1),
        ({ z with runs := z.runs ++ [⟨p, 1, plan, n, some n₁, some sd, z.gOf p plan, ⟨none, [], [], false⟩, false, none⟩] }, s))
    else pure (none, (z, s))
  | .inr (.adopt i n₂), (z, s) =>
    match z.runs[i]? with
    | some r => if r.me = 0 ∧ r.other = none then do
        let (sd, s) ← o.sid ⟨r.plan, r.own, n₂⟩ (z, s)
        let z := z.named ⟨r.plan, r.own, n₂⟩ sd
        let (seed, z, s) ← o.seeds ⟨r.plan, r.own, n₂⟩ sd (z, s)
        pure (some ((seed 0 sd).requestTag 0), (z.setRun i { r with other := some n₂, sid := some sd }, s))
      else pure (none, (z, s))
    | none => pure (none, (z, s))
  | .inr (.deal rq t₁ t₂), (z, s) =>
    if ¬ c.At rq.plan.roles 0 ∧ rq.plan.Ok then o.deal rq t₁ t₂ (z, s) else pure (none, (z, s))
  | .inr (.part i x mac), (z, s) =>
    match z.runs[i]? with
    | some r =>
      match r.request, r.sid with
      | some rq, some sd =>
        let form : Prop := match x with | .inl _ => r.me = 0 | .inr _ => r.me = 1
        if r.st.part = none ∧ ¬ r.st.failed ∧ form then o.part i r rq sd x mac (z, s)
        else pure (none, (z, s))
      | _, _ => pure (none, (z, s))
    | none => pure (none, (z, s))
  | .inr (.body i b), (z, s) =>
    match z.runs[i]? with
    | some r =>
      match r.request with
      | some rq => if c.At rq.plan.roles (roleOf (1 - r.me)) then o.take i r b (z, s) else pure (none, (z, s))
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
            if r'.gs = r.gs then o.take i r b (z, s)
            else pure (none, (z.failRun i r, s))
          | none => pure (none, (z, s))
        | none => pure (none, (z, s))
      | _, _ => pure (none, (z, s))
    | none => pure (none, (z, s))
  | .inr (.sign (.batch ..)), (z, s) => pure (none, (z, s))
  | .inr (.sign (.nonce ..)), (z, s) => pure (none, (z, s))
  | .inr (.sign (.prepare ..)), (z, s) => pure (none, (z, s))
  | .inr (.sign x), (z, s) => (fun r => (r.1, (z, r.2))) <$> o.sign x (z, s)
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
        let (seed, z, s) ← o.seeds rq sd (z, s)
        pure (some (seed 2 sd).onlineMac, (z, s))
      | _, _ => pure (none, (z, s))
    | none => pure (none, (z, s))

/-- **The engine's own operations** over a hook, with the matrix `A`, the corruption `c` and the pieces of the key that the
honest dealer reads: each as the corresponding ask of `Statement.Real.engine` does it. -/
def Ops.ofHook (h : Hook F M W Q R σ) (A : Mat) (c : Corruption) (piece : Party → ModPair) : Ops F M W Q R σ where
  ora y u := do
    let (r, s) ← h.ora y u.2
    let z := match y, r with
      | .inr (.sid rq), sd => u.1.named rq sd
      | .inr (.digest salt _ _), _ => { u.1 with forgerKeys := u.1.forgerKeys ++ [salt] }
      | .inr (.mac k _), _ => { u.1 with forgerKeys := u.1.forgerKeys ++ [k] }
      | _, _ => u.1
    pure (r, (z.keyCheck (h.hiddenKeys s), s))
  sid rq u := h.ora (.inr (.sid rq)) u.2
  seeds rq sd u := h.seedsZ c rq sd u.1 u.2
  deal rq t₁ t₂ u := do
    let (sd, s) ← h.ora (.inr (.sid rq)) u.2
    let z := u.1.named rq sd
    let (seed, z, s) ← h.seedsZ c rq sd z s
    if t₁ = (seed 0 sd).requestTag 0 ∧ t₂ = (seed 1 sd).requestTag 1 then do
      let (out, s) ← h.run (dealer A rq sd (seed 0) (seed 1) (keyPieceAt piece rq.plan.roles 0)
        (keyPieceAt piece rq.plan.roles 1)) s
      pure (some out, ({ z with dealt := z.dealt ++ [(rq, sd, out)] }, s))
    else pure (none, (z, s))
  part i r rq sd x mac u := do
    let (seed, z, s) ← h.seedsZ c rq sd u.1 u.2
    let I := Run.inputs F M A r rq sd seed
    let x : Part F M := match x with | .inl p => .inl (p.restrict rq) | .inr p => .inr (p.restrict rq)
    let (mac', s) ← h.run (ask' (.mac (I.seedD sd).linkMac (match x with | .inl p => .one p | .inr p => .two p))) s
    let given : Prop := ¬ c.At rq.plan.roles 0 → ∃ d ∈ z.dealt, d.1 = rq ∧ d.2.1 = sd ∧
      (match x with | .inl p => d.2.2.1 = (p, mac) | .inr p => d.2.2.2 = (p, mac))
    let z := z.slip .part (mac = mac' ∧ ¬ given)
    let P : Part F M := match x with
      | .inl p => .inl ((p - (I.seedD sd).padOne).restrict rq)
      | .inr p => .inr ((p - (I.seedD sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq)
    if mac = mac' ∧ (Part.tags F M P).isSome then do
      let st := { r.st with part := some P }
      let (gs, s) ← h.run (I.digests P) s
      let r := { r with st := st, gs := some gs }
      if r.me = 0 then do
        let ((out, st), s) ← h.run (I.send P st) s
        pure (some (some (z.seen c rq I out), false), (z.setRun i { r with st := st }, s))
      else pure (some (none, false), (z.setRun i r, s))
    else pure (none, (z.setRun i { r with st := { r.st with failed := true } }, s))
  take i r b u := u.1.takeBody h A c piece i r b u.2
  sign x u := h.sign x u.2
end Ops

/-! ## The hosts -/
section Hosts
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) {F : Field₂} {M : EtaMac}

/-- The world with the fixed hash `H` and the fixed ExpandA `E`, in which the hosts run. -/
abbrev EW : World := .plain H E
/-- The calls of a forger of the real game: the world's oracles, the engine's oracles, and the asks of the engine. -/
abbrev FCall (W : World) (F : Field₂) (M : EtaMac) := (W.Q ⊕ Call F M) ⊕ RAsk F M
/-- The answers to the forger's calls. -/
abbrev FReply (W : World) (F : Field₂) (M : EtaMac) : FCall W F M → Type := Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)
/-- A table of the engine's random oracles: the values drawn so far. -/
abbrev Table (F : Field₂) (M : EtaMac) := (x : Call F M) → Option (Call.Reply F M x)
/-- The pieces of the key, listed by the party that lacks them: those that the forger named, and for `P*` the rest of the
stock key, as the games set them. -/
def truePiece (c : Corruption) (s : Pair) (named : Party → ModPair) : Party → ModPair :=
  update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
/-- The engine's random oracles in this world, drawn as they are read, as a host on their table. -/
def oracles : (y : (EW H E).Q ⊕ Call F M) → Table F M → PMF (Two (EW H E).R (Call.Reply F M) y × Table F M) :=
  fun y T => LowerBounds.Exact.law (keeps (ν F M) y T)

variable (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
  (keys : Party → PairKey)
/-- The steps of ideal preprocessing and signing in this world, with the true pieces, as a host on the state of signing. -/
def idealParties : (y : (EW H E).Q ⊕ Protocol.Ask M) → Protocol.State M →
    PMF (Two (EW H E).R Protocol.Ask.Reply y × Protocol.State M) :=
  fun y st => LowerBounds.Exact.law (Protocol.parties (EW H E) c a s (truePiece c s named) y st)

/-- The hook of the real game with random seeds, with the true pieces. -/
abbrev hookRandom : Hook F M (EW H E) ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (RandState F M) :=
  Hook.random (EW H E) c a s (truePiece c s named) Fpr keys
/-- **The real engine with random seeds**, as one step of the second stage of `randGame`: the engine over the hook with random
seeds and the true pieces, with the engine's oracles drawn as they are read. -/
def hostRandom : (x : FCall (EW H E) F M) → (RState F M × RandState F M) × Table F M →
    PMF (FReply (EW H E) F M x × (RState F M × RandState F M) × Table F M) :=
  under (oracles H E) (engineWith c (Ops.ofHook (hookRandom H E Fpr c a s named keys) a.2 c (truePiece c s named)))
/-- The first state of the real engine with random seeds. -/
def startRandom : (RState F M × RandState F M) × Table F M := ((RState.init F M, RandState.init), fun _ => none)
/-- What the tests read of a state of the real engine with random seeds: the log of signing and the count of slips. -/
def seenRandom (u : (RState F M × RandState F M) × Table F M) : Log × ℕ := (u.1.2.proto.log, u.1.1.slips.length)

/-- **The engine over the planted hook**, as one step of the second stage of `Protocol.game` for the simulator: the engine over
the planted hook with the named pieces, with the asks of the planted hook answered by the ideal preprocessing and signing with
the true pieces. -/
def hostPlanted : (x : FCall (EW H E) F M) → (RState F M × SimState F M) × Protocol.State M →
    PMF (FReply (EW H E) F M x × (RState F M × SimState F M) × Protocol.State M) :=
  under (idealParties H E c a s named) (engineWith c (Ops.ofHook (Hook.planted (EW H E) c a Fpr keys named) a.2 c named))
/-- The first state of the engine over the planted hook. -/
def startPlanted : (RState F M × SimState F M) × Protocol.State M := ((RState.init F M, SimState.init), ⟨[], [], [], []⟩)
/-- What the tests read of a state of the engine over the planted hook: the log of signing and the count of slips. -/
def seenPlanted (u : (RState F M × SimState F M) × Protocol.State M) : Log × ℕ := (u.2.log, u.1.1.slips.length)

/-- A way for a batch to join signing in the real engine with random seeds, in place of the hook's `settle`: from the seeds of
each piece, the request, its name, the engine's state and the state of signing, it gives the new state and the indices in
signing of the batch's fresh nonces. -/
abbrev Kernel (W : World) (F : Field₂) (M : EtaMac) := (Piece → Sid → Seed F M) → Request → Sid → RState F M → RandState F M →
  Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (RandState F M × List ℕ)
/-- **The real engine with random seeds, pieces `pc` for the honest dealer and a kernel** `φ`: as `hostRandom`, with the
honest dealer's tags on the pieces `pc` (the true pieces in the real game, the named ones in the simulator; they agree off
`P*`), and a batch joining signing through `φ`. Signing itself keeps the true pieces. -/
def hostKernel (pc : Party → ModPair) (φ : Kernel (EW H E) F M) : (x : FCall (EW H E) F M) →
    (RState F M × RandState F M) × Table F M → PMF (FReply (EW H E) F M x × (RState F M × RandState F M) × Table F M) :=
  under (oracles H E) (engineWith c (Ops.ofHook { hookRandom H E Fpr c a s named keys with settle := φ } a.2 c pc))
end Hosts

/-! ## Records from the seeds' own values -/
section Ideal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} (c : Corruption) (A : Mat) (piece : Party → ModPair)
/-- **The records of a batch from the seeds' own values**, appended to the state of signing as `Statement.Real.records`
appends them: the batch as `newBatch` makes it, with the keys of the seeds; each fresh nonce with its pieces from the seeds
and their true rounding; and each attempt as `newAttempt` makes it, on its nonce's record in signing (fresh, or old by its
index), with the pieces, values `η` and keys of the seeds and the true masked high bits. The tags of a corrupt dealer are those
that each honest signer took; under an honest dealer it reads no run. It gives the indices in signing of the batch's fresh nonces. -/
def ideal (seedP : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (z : RState F M) (st : Protocol.State M) :
    Protocol.State M × List ℕ :=
  let roles := rq.plan.roles
  let runOf (i : Signer) := z.runs.find? fun r => r.me = i ∧ r.sid = some sd ∧ r.party = roles (roleOf i)
  let partOf (i : Signer) := if c.At roles 0 then ((runOf i).bind (·.st.part)).bind (Part.tags F M) else none
  let seed (K : Piece) := seedP K sd
  let bkey (i : Signer) := (seed (verifierPiece i)).batchKey
  let b := newBatch c piece roles bkey bkey fun i => ((partOf i).map (·.1)).getD 0
  let base := st.nonces.length
  let fresh : List Protocol.NonceRec := (List.range rq.plan.fresh).map fun k =>
    let X : Piece → NoncePiece := fun K => (seed K).nonce (toCap k)
    (⟨roles, X, gOf X, fun _ => none, fun _ => false⟩ : Protocol.NonceRec)
  let nonces := st.nonces ++ fresh
  let attempt (t : ℕ) : Protocol.AttemptRec M :=
    let j := rq.plan.placeOf t
    let idx := if j < rq.plan.fresh then base + j else ((rq.plan.oldAt j).bind fun x => z.indexOf (x.1, x.2.val)).getD 0
    let n := nonces.getD idx (⟨roles, 0, 0, fun _ => none, fun _ => false⟩ : Protocol.NonceRec)
    let P (K : Piece) := (seed K).attempt (toCap t)
    let eta (i : Signer) := (seed (pieceOf i)).eta (toCap t)
    let akey (i : Signer) := (seed (verifierPiece i)).attemptKey (toCap t)
    let w1 := w1Of (x's A n.X (fun K => maskImage A (P K)) fun K => dither'Of (P K))
    newAttempt c A b idx n P eta (w1 + eta 0 + eta 1) akey akey fun i => ((partOf i).map fun tg => tg.2 (toCap t)).getD 0
  (⟨st.batches ++ [b], nonces, st.attempts ++ (List.range rq.plan.attempts.length).map attempt, st.log⟩,
    (List.range rq.plan.fresh).map (base + ·))
/-- The fields of a seed that signing reads. -/
def Seed.fields (v : Seed F M) : Laws.Fields M := ⟨v.nonce, v.attempt, v.eta, v.batchKey, v.attemptKey⟩
/-- A seed with the fields that signing reads set to `ω`. -/
def Seed.withFields (v : Seed F M) (ω : Laws.Fields M) : Seed F M :=
  { v with nonce := ω.nonce, attempt := ω.attempt, eta := ω.eta, batchKey := ω.batchKey, attemptKey := ω.attemptKey }
/-- The piece that the party `c.party` lacks under the roles: the hidden piece of a batch when that party is corrupt, and
the piece that the ideal preprocessing draws itself when no party is. -/
def hiddenPiece (roles : Roles) : Piece := lackedBy (c.role roles)
/-- The seeds of each piece, with the signing fields of the hidden seed at the name `sd` set to `ω`. -/
def seedsWith (roles : Roles) (sd : Sid) (seedP : Piece → Sid → Seed F M) (ω : Laws.Fields M) : Piece → Sid → Seed F M :=
  fun K s' => if K = hiddenPiece c roles ∧ s' = sd then (seedP K s').withFields ω else seedP K s'
/-- A kernel of the hidden signing fields of a batch: from the seeds of each piece, the request, its name, the engine's state
and the state of signing, a distribution of the signing fields of the hidden seed at the name. -/
abbrev FieldKernel (F : Field₂) (M : EtaMac) :=
  (Piece → Sid → Seed F M) → Request → Sid → RState F M → Protocol.State M → PMF (Laws.Fields M)
/-- The kernel reads of the seeds only the signing fields of the hidden seed, at the name and at the names of the plan's old
nonces, the seeds of the other pieces when a party is corrupt (and none of them when no party is), and of the engine's
state only signing's index. -/
def FieldKernel.Reads (κ : FieldKernel F M) : Prop :=
  ∀ (seedP seedP' : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (z z' : RState F M) (st : Protocol.State M),
    (∀ s', (s' = sd ∨ s' ∈ rq.plan.old.map (·.1)) →
      (seedP (hiddenPiece c rq.plan.roles) s').fields = (seedP' (hiddenPiece c rq.plan.roles) s').fields) →
    (c.active = true → ∀ K, K ≠ hiddenPiece c rq.plan.roles → seedP K = seedP' K) → z.index = z'.index →
    κ seedP rq sd z st = κ seedP' rq sd z' st
variable (W : World)
/-- **The framed kernel** of `κ`: it draws the hidden signing fields by `κ`, and joins the batch with the records from the
seeds with the hidden seed's signing fields at the name set to the draw, under the pieces `piece`. -/
def framed (κ : FieldKernel F M) : Kernel W F M := fun seedP rq sd z st => do
  let ω ← sample (κ seedP rq sd z st.proto)
  pure (let r := ideal c A piece (seedsWith c rq.plan.roles sd seedP ω) rq sd z st.proto; ({ st with proto := r.1 }, r.2))
/-- The hidden seed's own signing fields. -/
def keepFields : FieldKernel F M := fun seedP rq sd _ _ => PMF.pure (seedP (hiddenPiece c rq.plan.roles) sd).fields
/-- **The kernel that keeps the seeds' own values**: the batch joins signing with the records from the seeds as they are. -/
def keep : Kernel W F M := framed c A piece W (keepFields c)
variable {W}
/-- The setting of a batch for the law of the hidden signing fields, when the party `c.party` is its corrupt signer `i`:
the seed that `i` shares with the dealer, seed `C`, the hidden seed (at other names with the pieces of its nonces given by
`oldX`), `i`'s piece of the key under the pieces `piece`, and no kept roundings (the law does not read them). -/
def postSetting (i : Signer) (seedP : Piece → Sid → Seed F M) (rq : Request) (sd : Sid)
    (oldX : Sid → Fin cap → NoncePiece) : Laws.Setting F M :=
  ⟨A, rq, sd, i, seedP (pieceOf i), seedP 2, fun s' => { seedP (pieceOf (1 - i)) s' with nonce := oldX s' },
    seedP (pieceOf (1 - i)) sd, keyPieceAt piece rq.plan.roles (pieceOf i), fun _ => 0⟩
/-- The hidden piece of an old nonce as signing holds it: the record at the nonce's index, if it has one, and else the
seed's. -/
def heldX (J : Piece) (seedP : Piece → Sid → Seed F M) (z : RState F M) (st : Protocol.State M) (s' : Sid) (n : Fin cap) :
    NoncePiece :=
  match z.indexOf (s', n.val) with
  | some k => (st.nonces.getD k ⟨1, 0, 0, fun _ => none, fun _ => false⟩).X J
  | none => (seedP J s').nonce n
/-- **The kernel that draws the hidden signing fields afresh.** With no corrupt party, or a corrupt dealer, they are uniform.
With a corrupt signer `i`, they are drawn by `Laws.Setting.kernel` given the true roundings of the fresh nonces, the tags
that `i` sees and the true masked high bits, in the setting whose old hidden nonce pieces are those that signing holds. -/
def redrawFields : FieldKernel F M := fun seedP rq sd z st =>
  match (if c.active then signerOf c rq.plan.roles else none) with
  | none => unif (Laws.Fields M)
  | some i =>
    let J := pieceOf (1 - i)
    let S := postSetting A piece i seedP rq sd fun s' => (seedP J s').nonce
    let S' := postSetting A piece i seedP rq sd (heldX J seedP z st)
    let ω : Laws.Hidden M := ((seedP J sd).fields, if i = 1 then (seedP J sd).halves else (seedP J sd).halvesB)
    S'.kernel (fun k => Nunatak.gOf fun L => (S.seeds ω L sd).nonce k) (S.tags ω)
      (fun t => S.w1At ω t + (S.seeds ω 0 sd).eta t + (S.seeds ω 1 sd).eta t)
variable (W)
/-- **The kernel that redraws the hidden signing fields**, as the simulator's ideal preprocessing does. -/
def redraw : Kernel W F M := framed c A piece W (redrawFields c A piece)
end Ideal

/-! ## Agreement on live runs, and the claims -/
/-- **Two hosts agree on live runs**, each from its first state and read through what the tests see of its states (the log of
signing and the count of slips): for every program and every test of its result, the log and the count that is zero once the
count is positive, the mean of the test is the same under both. -/
def SameLive {Q : Type} {R : Q → Type} {σ τ : Type} (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) (o : σ → Log × ℕ)
    (h' : (x : Q) → τ → PMF (R x × τ)) (t : τ) (o' : τ → Log × ℕ) : Prop :=
  ∀ (α : Type) (p : Prog Q R α) (f : α × Log × ℕ → ℝ≥0∞), (∀ a l n, 0 < n → f (a, l, n) = 0) →
    mean (lawWith h p s) (fun r => f (r.1, o r.2)) = mean (lawWith h' p t) (fun r => f (r.1, o' r.2))

/-- **The real engine with random seeds and the engine over the planted hook agree on live runs**, for every hash, ExpandA,
field of the checks, field of the tag on `η`, function in place of the PRF, corruption, matrix, stock key, named pieces and
named pair keys. -/
def LiveAgree : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey),
  SameLive (hostRandom H E Fpr c a s named keys) startRandom seenRandom
    (hostPlanted H E Fpr c a s named keys) startPlanted seenPlanted

/-- **The records that the signers computed are those of the seeds' own values, on live runs.** The real engine with random
seeds agrees on live runs with the same engine in which a batch joins signing with the records from the seeds' own values: the
rounding of each fresh nonce and the masked high bits of each attempt are the true ones, and an honest signer's tags from an
honest dealer are the true tags. -/
def KeepAgree : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey),
  SameLive (hostRandom H E Fpr c a s named keys) startRandom seenRandom
    (hostKernel H E Fpr c a s named keys (truePiece c s named) (keep c a.2 (truePiece c s named) (EW H E))) startRandom
    seenRandom
end Nunatak.Engine
