import Nunatak.Engine.Statement.Real
import Nunatak.Statement.Completes
/-! # Honest parties deliver a batch, and the check refuses a false dealt bit

A bound on forgers holds as well for an engine that never delivers a batch. This file states that the engine of
`Statement.Real` does deliver to two honest signers, and gives a control in which it must not. `Statement.Beside` does the same for
a batch beside a corrupt signer, and `Statement.Attempts` follows delivered batches into signing.

**The schedule.** The network starts a run of `E₁`, lets `E₂` join, gives `E₁` the bytes of `E₂`, gets the dealer's message, gives
each signer its part, and then relays the bodies in turn, to `E₂` first, until both runs are delivered or one refuses
(`schedule`).

**Honest parties deliver.** With no corrupt party and a batch name that the engine has not met, the schedule ends with both
runs delivered, after 22 bodies of `E₁` and 21 of `E₂` (14 and 13 if the plan has no fresh nonce), none of them empty. The batch
joins signing with the records that the ideal preprocessing of `Statement.Protocol` makes from the seeds' values: each nonce
with the rounding `g` of its three pieces, and each attempt with `ŵ₁ = w₁ + η_A + η_B` and true tags (`Delivers`). The plan may
name old nonces that both signers kept. Batches that run in turn from the empty state, each free to name nonces of earlier
ones, are all delivered if their names differ (`DeliversInTurn`). A first batch of one nonce and one attempt then signs if both
tests pass on the seeds' values (`DeliversAndSigns`). That claim gives no chance of signing, and `Statement.Attempts` gives one.

**The control.** A corrupt dealer sends its own message. One such dealer adds a difference `δ` to the dealt bits and follows
Algorithm 6 on them in all else (`dealerWith`). With `δ = 0` it is the honest dealer, and the batch is delivered
(`ZeroDelivers`). With `δ ≠ 0` both signers take their parts and hold equal digests, so the MACs, the decoding of the tags and
the comparison of digests let the false bit pass (`FalseBitTaken`). The test of the dealer's proof stops it: `E₂` refuses `E₁`'s
first body but for the chance of `Check.Sound` (`FalseBitRefused`). It is the one claim here that needs the test to refuse.
For any corrupt dealer the file shows less: a false dealt bit makes a relation of the dealer's proof false, so a run fails or
the model notes the slip `dealerRel` (`FalseBitFailsOrSlips`). No party reads that note, and with it the false batch can join
signing. `Statement.Bound` bounds the chance that it is the first slip, in the game with random seeds (`FirstSlip .dealerRel`).

**The form of the claims.** A claim *on every path* (`Leaves`) holds whatever the parties draw, whatever the world answers,
and whatever value each point of the engine's oracles takes. So it holds with probability 1 under random oracles, and for
every fixed function in their place. The claims hold for every function `Fpr` in place of the PRF, all pair keys, every matrix and
all pieces of the key.

**Modelling choices, the model's and not the design's.** The network calls the name oracle on the request itself, so that
the claims can name the batch. A batch needs a name that the engine has not met (`Unused`): a run finds the other
signer's run by its name. Under a random oracle a new request gets such a name but for the chance of a clash, which
`Statement.Bound` counts, and no claim here joins the two. A run from a given state starts with empty tables of the oracles,
which allows every path that a table left by earlier calls allows. The stock of nonces (`InStock`) and the truth of records (`TrueRecords`) do not read the
marks of signing. So `Delivers` also delivers a plan that names a spent nonce, which the specification's round 1 refuses. In
the model, signing refuses each attempt on such a nonce (`RState.takes`).

**What is not covered.** Other orders of delivery, and batches that run side by side. The control is for dealt bits alone. A
corrupt dealer also chooses its tags for signing, as it does in the ideal preprocessing, and a signer takes any tags that
decode and tests them only in signing. No claim here follows such tags into signing. The chance of
`FalseBitRefused` is for the one dealer `dealerWith`, in a first batch; a dealer that adapts its proof or makes many proofs is
the subject of `Check.FiatShamir` and `Statement.Bound`. All that `Statement.Real` leaves out is left out here, the bytes on the
links among it. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Finset Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-! ## The network -/
section Network
/-- A program of the network: it calls the world's oracles and the engine's, and asks the honest parties. -/
abbrev Net (W : World) (F : Field₂) (M : EtaMac) :=
  Prog ((W.Q ⊕ Call F M) ⊕ RAsk F M) (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M))
/-- The dealer's message: the padded part of each signer with its MAC. -/
abbrev Message (F : Field₂) (M : EtaMac) := (PartOne F M × B32) × (PartTwo F M × B32)
variable {W : World} {F : Field₂} {M : EtaMac}
/-- One ask of the honest parties. -/
def Net.ask (x : RAsk F M) : Net W F M x.Reply :=
  call (R := Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) (Sum.inr x)
/-- The network runs a program of the engine's oracles itself. -/
def Net.hash {α : Type} (p : Ask F M α) : Net W F M α :=
  p.via fun y => call (R := Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) (Sum.inl (Sum.inr y))
/-- At most `n` relays in turn: run `i` takes the next body, then run `j`, then `i` again, and so on. They stop when a run
refuses, with the answer `false`, or when both runs are delivered, with the answer `true`. `other` says whether run `j` is
delivered already. -/
def relays : ℕ → ℕ → ℕ → Bool → Net W F M Bool
  | 0, _, _, _ => pure false
  | n + 1, i, j, other => do
    match ← Net.ask (.relay i) with
    | none => pure false
    | some (_, done) => if done ∧ other then pure true else relays n j i done
/-- How the network gets the dealer's message on a request with its name and the signers' tags. -/
abbrev Dealing (W : World) (F : Field₂) (M : EtaMac) := Request → Sid → B32 → B32 → Net W F M (Option (Message F M))
/-- The network asks the honest dealer. -/
def askDealer : Dealing W F M := fun rq _ t₁ t₂ => Net.ask (.deal rq t₁ t₂)
/-- The network holds the corrupt dealer, and makes the message by a program `D` of the engine's oracles. -/
def ownDealer (D : Request → Sid → Ask F M (Message F M)) : Dealing W F M := fun rq sd _ _ => some <$> Net.hash (D rq sd)
/-- **The schedule** of one batch, whose two runs get the numbers `base` and `base + 1`: start, join, adopt, the name of the
request, the dealer's message, both parts, and at most 43 relays in turn. It returns the request, its name and whether both
runs were delivered, or `none` if a signer refuses the plan or the dealer the request. -/
def schedule (deal : Dealing W F M) (plan : Plan) (base : ℕ) : Net W F M (Option (Request × Sid × Bool)) := do
  match ← Net.ask (.start plan) with
  | none => pure none
  | some n₁ =>
  match ← Net.ask (.join plan n₁) with
  | none => pure none
  | some (n₂, t₂) =>
  match ← Net.ask (.adopt base n₂) with
  | none => pure none
  | some t₁ =>
  let rq : Request := ⟨plan, n₁, n₂⟩
  let sd ← Net.hash (ask' (.sid rq))
  match ← deal rq sd t₁ t₂ with
  | none => pure none
  | some (one, two) =>
  let _ ← Net.ask (.part base (.inl one.1) one.2)
  let _ ← Net.ask (.part (base + 1) (.inr two.1) two.2)
  let ok ← relays 43 (base + 1) base false
  pure (some (rq, sd, ok))
/-- `n` batches in turn with the honest dealer, after the batches `past`, each with the plan that `next` picks from the
requests and names of the batches before it. It returns the requests and names, and whether all were delivered. -/
def inTurn (next : List (Request × Sid) → Plan) : ℕ → List (Request × Sid) → Net W F M (List (Request × Sid) × Bool)
  | 0, past => pure (past, true)
  | n + 1, past => do
    match ← schedule askDealer (next past) (2 * past.length) with
    | none => pure (past, false)
    | some (rq, sd, ok) => if ok then inTurn next n (past ++ [(rq, sd)]) else pure (past ++ [(rq, sd)], false)
/-- A program of signing's network, with each ask sent as a step of signing. -/
def Net.signing {α : Type} (p : Prog (W.Q ⊕ Protocol.Ask M) (Two W.R Protocol.Ask.Reply) α) : Net W F M α :=
  p.via fun
    | .inl y => call (R := Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) (Sum.inl (Sum.inl y))
    | .inr x => Net.ask (.sign x)
/-- A program of the network against the honest parties, as in the second stage of the real game: the engine over the real
hook, from the states `z` of the engine and `st` of signing, with the engine's oracles random. It returns the program's result
and both last states. -/
def play [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) {α : Type} (p : Net W F M α) (z : RState F M)
    (st : Protocol.State M) : W.Prog (α × RState F M × Protocol.State M) :=
  aside (ν F M) (p.serve (engine (Hook.real W c a s piece Fpr key) a.2 c piece) (z, st))
end Network

/-! ## What a delivered batch leaves -/
section Delivered
variable {F : Field₂} {M : EtaMac}
/-- The engine has not met the name `sd`: no run holds it, no batch of that name joined signing, no nonce of it is kept,
dropped or indexed, no request has it, and no plan read it. -/
def Unused (z : RState F M) (sd : Sid) : Prop :=
  (∀ r ∈ z.runs, r.sid ≠ some sd) ∧ sd ∉ z.settled ∧ (∀ e ∈ z.kept, e.2.1 ≠ sd) ∧ (∀ e ∈ z.dropped, e.2.1 ≠ sd) ∧
  (∀ e ∈ z.index, e.1.1 ≠ sd) ∧ (∀ e ∈ z.names, e.2 ≠ sd) ∧ sd ∉ z.read
variable (A : Mat) (piece : Party → ModPair) (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey)
/-- Signer `i` *holds* nonce `x` (a batch's name and a place in it) under the given roles: it kept the nonce under these roles,
with no rounding but that of its three pieces from the seeds, and has not dropped it. -/
def HeldBy (z : RState F M) (roles : Roles) (x : Sid × Fin cap) (i : Signer) : Prop :=
  let X : Piece → NoncePiece := fun K => (seedOf F M Fpr key roles K x.1).nonce x.2
  (roles (roleOf i), x.1, x.2.val, roles, gOf X) ∈ z.kept ∧ (roles (roleOf i), x.1, x.2.val) ∉ z.dropped ∧
    ∀ e ∈ z.kept, e.1 = roles (roleOf i) → e.2.1 = x.1 → e.2.2.1 = x.2.val → e.2.2.2.2 = gOf X
/-- Signing holds a record of nonce `x`, at its index, with the given roles, its three pieces from the seeds and their
rounding. The record's marks (the attempt that a signer serves, and whether it spent the nonce) are free. -/
def Recorded (z : RState F M) (st : Protocol.State M) (roles : Roles) (x : Sid × Fin cap) : Prop :=
  let X : Piece → NoncePiece := fun K => (seedOf F M Fpr key roles K x.1).nonce x.2
  ∃ k n, z.indexOf (x.1, x.2.val) = some k ∧ st.nonces[k]? = some n ∧ n.roles = roles ∧ n.X = X ∧ n.g = gOf X
/-- Nonce `x` is *in stock* under the given roles: both signers hold it, and signing holds a record of it. A nonce that the
signers spent in signing is still in stock. -/
def InStock (z : RState F M) (st : Protocol.State M) (roles : Roles) (x : Sid × Fin cap) : Prop :=
  (∀ i : Signer, HeldBy Fpr key z roles x i) ∧ Recorded Fpr key z st roles x
/-- The state of signing once the batch of request `rq` with name `sd` has joined it with **true records**: those that the
ideal preprocessing makes with no corrupt party (`newBatch`, `newAttempt`) when its values are those of the seeds. The batch
has the seeds' keys and true key tags. Each fresh nonce has the seeds' three pieces `X` and `g = gOf X`. Each attempt
has the index of its nonce (a fresh one after the nonces so far, an old one at its index in `z`), the seeds' pieces, values
`η` and keys, `ŵ₁ = w₁ + η_A + η_B` for the high bits `w₁` of its true values, and true tags. -/
def joined (rq : Request) (sd : Sid) (z : RState F M) (st : Protocol.State M) : Protocol.State M :=
  let roles := rq.plan.roles
  let seed := seedOf F M Fpr key roles
  let honest : Corruption := ⟨0, false⟩
  let bkey (i : Signer) := (seed (verifierPiece i) sd).batchKey
  let b := newBatch honest piece roles bkey bkey 0
  let nonce (j : ℕ) : Protocol.NonceRec :=
    let X : Piece → NoncePiece := fun K => noncePiece (seed K) sd rq.plan j
    ⟨roles, X, gOf X, fun _ => none, fun _ => false⟩
  let index (j : ℕ) : ℕ := if j < rq.plan.fresh then st.nonces.length + j
    else ((rq.plan.oldAt j).bind fun x => z.indexOf (x.1, x.2.val)).getD 0
  let attempt (t : ℕ) : Protocol.AttemptRec M :=
    let j := rq.plan.placeOf t
    let P (K : Piece) := (seed K sd).attempt (toCap t)
    let eta (i : Signer) := (seed (pieceOf i) sd).eta (toCap t)
    let akey (i : Signer) := (seed (verifierPiece i) sd).attemptKey (toCap t)
    newAttempt honest A b (index j) (nonce j) P eta (highBitsOf A (nonce j).X P + eta 0 + eta 1) akey akey 0
  ⟨st.batches ++ [b], st.nonces ++ (List.range rq.plan.fresh).map nonce,
    st.attempts ++ (List.range rq.plan.attempts.length).map attempt, st.log⟩
/-- The batch of request `rq` with name `sd` was **delivered** between the states `z`, `st` and `z'`, `st'`. -/
structure Delivered (rq : Request) (sd : Sid) (z : RState F M) (st : Protocol.State M) (z' : RState F M)
    (st' : Protocol.State M) : Prop where
  /-- There are two new runs, of `E₁` and `E₂`, on this request and name. Both are delivered and neither failed. Each took
  all bodies of the other. `E₁` sent 22 bodies and `E₂` 21, or 14 and 13 with no fresh nonce, and none is empty. -/
  runs : ∃ r₀ r₁ : Run F M, z'.runs = z.runs ++ [r₀, r₁] ∧ r₀.me = 0 ∧ r₁.me = 1 ∧
    (∀ r ∈ [r₀, r₁], r.party = rq.plan.roles (roleOf r.me) ∧ r.request = some rq ∧ r.sid = some sd ∧ r.done = true ∧
      r.st.delivered ∧ r.st.failed = false ∧ (⟨none, [], none, none, none⟩ : Body F) ∉ r.st.mine) ∧
    r₀.st.theirs = r₁.st.mine ∧ r₁.st.theirs = r₀.st.mine ∧
    r₀.st.mine.length = (if 0 < rq.plan.fresh then 22 else 14) ∧ r₁.st.mine.length = (if 0 < rq.plan.fresh then 21 else 13)
  /-- The batch joined signing. -/
  settled : z'.settled = z.settled ++ [sd]
  /-- Its records are true, and signing is otherwise as it was. -/
  records : st' = joined A piece Fpr key rq sd z st
  /-- Each fresh nonce of the batch is in stock, so the signers take a later plan under the same roles that names it. -/
  fresh : ∀ k : Fin cap, k.val < rq.plan.fresh → InStock Fpr key z' st' rq.plan.roles (sd, k)
  /-- Each nonce that was in stock still is. -/
  old : ∀ roles x, InStock Fpr key z st roles x → InStock Fpr key z' st' roles x
  /-- No slip came, if the signers' fresh bytes are new and differ. -/
  slips : (∀ r ∈ z.runs, r.own ≠ rq.n₁ ∧ r.own ≠ rq.n₂) → rq.n₁ ≠ rq.n₂ → z'.slips = z.slips
/-- Every record of signing is true: each nonce has the rounding of its pieces; and each attempt names a nonce with the
roles of its batch, and has `ŵ₁ = w₁ + η_A + η_B` on that nonce's pieces and its own, true key tags and true tags. The marks,
messages and challenges of signing are free. -/
def TrueRecords (st : Protocol.State M) : Prop :=
  (∀ n ∈ st.nonces, n.g = gOf n.X) ∧ ∀ t ∈ st.attempts, ∃ n, st.nonces[t.nonce]? = some n ∧ n.roles = t.batch.roles ∧
    t.maskedW1 = highBitsOf A n.X t.P + t.eta 0 + t.eta 1 ∧ ∀ i : Signer,
      t.batch.keyTag i = keyTags (t.batch.key i) (keyPieceAt piece n.roles (pieceOf i)) ∧
      t.tag i = attemptTags (t.batch.key i).1 (t.key i)
        (xi (n.X (pieceOf i)), xi' A n.g (pieceOf i) (n.X (pieceOf i)) (t.P (pieceOf i))) (t.eta i)
end Delivered

/-! ## Honest parties deliver -/
/-- **Honest parties deliver a batch.** Let no party be corrupt. Take any states of the engine and of signing, and a
well-formed plan whose old nonces, if any, are in stock under its roles. On every path the schedule with the honest dealer
returns a request on this plan with its name, and if the engine had not met that name, both runs are delivered and the
batch joins signing with true records (`Delivered`). In the empty state every name is unused. An old nonce may be spent. -/
def Delivers : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (Fpr : PairKey → Sid → Seed F M)
    (key : Party → PairKey) (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (plan : Plan)
    (z : RState F M) (st : Protocol.State M),
  plan.Ok → (∀ x ∈ plan.old, InStock Fpr key z st plan.roles x) →
  Leaves (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧
      (Unused z sd → ok = true ∧ Delivered a.2 piece Fpr key rq sd z st r.2.1 r.2.2))
    (play W ⟨p, false⟩ a s piece Fpr key (schedule askDealer plan z.runs.length) z st)

/-- **A first batch is delivered with probability 1.** With no corrupt party, from the empty states, in any world, the
schedule on a well-formed plan with no old nonce delivers its batch. -/
def DeliversFirst : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (Fpr : PairKey → Sid → Seed F M)
    (key : Party → PairKey) (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (plan : Plan),
  plan.Ok → plan.old = [] →
  W.Pr ((fun r => ∃ rq sd, r.1 = some (rq, sd, true) ∧ rq.plan = plan ∧
      Delivered a.2 piece Fpr key rq sd (RState.init F M) ⟨[], [], [], []⟩ r.2.1 r.2.2) <$>
    play W ⟨p, false⟩ a s piece Fpr key (schedule askDealer plan 0) (RState.init F M) ⟨[], [], [], []⟩) = 1

/-- Each plan that `next` picks is well formed, and each of its old nonces is a fresh nonce of an earlier batch with the same
roles. -/
def Follows (next : List (Request × Sid) → Plan) : Prop :=
  ∀ past, (next past).Ok ∧ ∀ x ∈ (next past).old,
    ∃ b ∈ past, b.2 = x.1 ∧ b.1.plan.roles = (next past).roles ∧ x.2.val < b.1.plan.fresh
/-- **Batches in turn are delivered, old nonces included.** Let no party be corrupt, and let `N` batches run in turn from the
empty states, each with a well-formed plan whose old nonces are fresh nonces of earlier batches with the same roles. On every
path on which the batches' names differ, all `N` are delivered and join signing in order, signing holds all their attempts,
and every record is true. So the premise of `Delivers` on old nonces can be met. -/
def DeliversInTurn : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (Fpr : PairKey → Sid → Seed F M)
    (key : Party → PairKey) (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (next : List (Request × Sid) → Plan) (N : ℕ),
  Follows next →
  Leaves (fun r => (r.1.1.map (·.2)).Nodup → r.1.2 = true ∧ r.1.1.length = N ∧
      (∀ k (hk : k < r.1.1.length), r.1.1[k].1.plan = next (r.1.1.take k)) ∧ r.2.1.settled = r.1.1.map (·.2) ∧
      r.2.2.attempts.length = (r.1.1.map (·.1.plan.attempts.length)).sum ∧ TrueRecords a.2 piece r.2.2)
    (play W ⟨p, false⟩ a s piece Fpr key (inTurn next N []) (RState.init F M) ⟨[], [], [], []⟩)

/-- **A delivered batch signs.** Let no party be corrupt, and let the network run the schedule from the empty states on the
plan with one fresh nonce and one attempt, then the five steps of signing in order. On every path, if both tests pass on
the seeds' values and the challenge has its 49 nonzero coefficients, `E₁` outputs the attempt's signature, and the stock verifier
accepts it. These are the premises of `Completes`, on the values of `Fpr` at the batch's name. The claim gives no chance that
they hold. For a message whose challenge can be whole, `Witness.Reaches` shows that they hold on every path for some function
in place of the PRF, and with positive chance under random seeds. Later attempts and a rate are in `Statement.Attempts`. -/
def DeliversAndSigns : Prop := ∀ [E : EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (roles : Roles) (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
  let W : World := .plain H expandA
  Leaves (fun r => ∃ rq sd, r.1.1 = some (rq, sd, true) ∧
      let X : Piece → NoncePiece := fun K => (seedOf F M Fpr key roles K sd).nonce 0
      let P : Piece → AttemptPiece := fun K => (seedOf F M Fpr key roles K sd).attempt 0
      ∀ J σ, PassesBoth E H a s piece roles J X P msg σ → Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P)) →
        r.1.2 = some σ ∧ accepts W.hash 55 (.of a (image a.2 s)) msg σ = pure True)
    (play W ⟨p, false⟩ a s piece Fpr key
      (do pure (← schedule askDealer ⟨roles, 1, [], [0]⟩ 0, ← Net.signing (deliver W msg m₁ m₂ m₃)))
      (RState.init F M) ⟨[], [], [], []⟩)

/-! ## The control: a false dealt bit -/
section Control
variable {F : Field₂} {M : EtaMac}
/-- **A dealer that adds `δ` to its dealt halves** and follows Algorithm 6 on them in all else. It is `dealer` with
`dealtHalves + δ` in place of `dealtHalves`: in the part for `E₂`, in the digest `g₀`, and in `E₂`'s values, from which it forms
the tables of its own proof and of `E₂`'s. So its digests, MACs and tags all hold. -/
def dealerWith (δ : (side : Side) → Halves side) (A : Mat) (rq : Request) (s : Sid) (seedA seedB : Sid → Seed F M)
    (keyA keyB : ModPair) : Ask F M (Message F M) := do
  let h (side : Side) : Halves side := dealtHalves A rq s seedA seedB side + δ side
  let dealt := (h .nonce, h .commit)
  let loc (j : Signer) (side : Side) (k : Fin cap) (i : Fin side.coords) : Nunatak.Adder.Local side.n :=
    let d := dealerCoord A rq s seedA seedB side k i
    localOf side.n j (if j = 0 then d.1 else d.2.1) (if j = 0 then d.2.2.1 else d.2.2.2) (h side k i)
  let t₁ := batchTables rq fun side k i => Adder.dealerRel₁ side.shape (loc 0 side k i)
  let t₂ := batchTables rq fun side k i => Adder.dealerRel₂ side.shape (loc 1 side k i)
  let g0 ← ask' (.digest (seedB s).salt s (.dealt dealt))
  let (levels, gs, _, _) ← proveFS t₁.1 t₁.2.1 t₂.2.1 t₁.2.2 t₂.2.2 (seedA s).proofDealer ((seedB s).proofDealer 0)
    (seedB s).salt s g0
  let own (j : Signer) := batchTables rq fun side k i => Adder.signerRel₁ side.shape j (loc j side k i)
  let c₁ := (seedB s).coins 0; let c₂ := (seedA s).coins 1
  let pair₁ := Check.Field.pair₁ F (own 0).1 (own 0).2.1 (own 0).2.2 (← weightsOf c₁.1) ((seedA s).proof 0) (points c₁)
  let pair₂ := Check.Field.pair₁ F (own 1).1 (own 1).2.1 (own 1).2.2 (← weightsOf c₂.1) ((seedB s).proof 1) (points c₂)
  let tags₁ := signingTags A rq s seedA seedB 0 keyA
  let tags₂ := signingTags A rq s seedB seedA 1 keyB
  let one : PartOne F M := (gs, pair₂, coinTags ((seedB s).coinKeys 1) c₂, fun k => encodeTag (tags₁.1 k),
    fun a => encodeAttempt (tags₁.2 a))
  let two : PartTwo F M := (dealt, levels, pair₁, coinTags ((seedA s).coinKeys 0) c₁, fun k => encodeTag (tags₂.1 k),
    fun a => encodeAttempt (tags₂.2 a))
  let one' := (one + (seedA s).padOne).restrict rq
  let two' := (two + (seedB s).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq
  pure ((one', ← ask' (.mac (seedA s).linkMac (.one one'))), (two', ← ask' (.mac (seedB s).linkMac (.two two'))))
/-- The dealer with the difference `δ`, on the seeds `A` and `B` and the pieces `A` and `B` of the key, which the dealer holds. -/
def dealerAdding (δ : (side : Side) → Halves side) (A : Mat) (piece : Party → ModPair) (Fpr : PairKey → Sid → Seed F M)
    (key : Party → PairKey) (rq : Request) (sd : Sid) : Ask F M (Message F M) :=
  dealerWith δ A rq sd (seedOf F M Fpr key rq.plan.roles 0) (seedOf F M Fpr key rq.plan.roles 1)
    (keyPieceAt piece rq.plan.roles 0) (keyPieceAt piece rq.plan.roles 1)
/-- The difference `δ` touches only bits that the dealer sends: dealt slots of the plan's items. -/
def OnPlan (plan : Plan) (δ : (side : Side) → Halves side) : Prop :=
  ∀ side k i l, δ side k i l ≠ 0 → k.val < plan.items side ∧ Nunatak.Adder.Dealt side.shape l
/-- The part `P` of `E₂` holds a false dealt bit: at a dealt slot of an item of the plan it differs from the honest dealer's. -/
def FalseBit (A : Mat) (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (rq : Request) (sd : Sid) (P : Part F M) :
    Prop :=
  ∃ side k i l, k.val < rq.plan.items side ∧ Nunatak.Adder.Dealt side.shape l ∧
    Inputs.dealtIn P side k i l ≠
      dealtHalves A rq sd (seedOf F M Fpr key rq.plan.roles 0) (seedOf F M Fpr key rq.plan.roles 1) side k i l
end Control

/-- **A false dealt bit fails a run or leaves a slip.** Let the dealer be corrupt, and let it make its message by any program `D`
of the engine's oracles, with draws of its own. Take any states and a plan that both signers take. On every path the schedule
returns a request on this plan with its name. If no earlier run holds that name, there are two new runs, and if `E₂`'s run holds
a part with a false dealt bit, then one of two things holds. Either a run failed and nothing joined signing, or the model
noted a new slip `dealerRel`. The slip is a note that no party reads, set when a run is delivered with a false relation of the
dealer's proof, and the false batch can then join signing. So the claim says that a false dealt bit makes a relation false. It
does not depend on the signers' test of the proof, which `FalseBitRefused` and `Statement.Bound` cover. -/
def FalseBitFailsOrSlips : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (Fpr : PairKey → Sid → Seed F M)
    (key : Party → PairKey) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (plan : Plan)
    (D : Request → Sid → Ask F M (Message F M)) (z : RState F M) (st : Protocol.State M),
  z.takes (plan.roles 1) plan → z.takes (plan.roles 2) plan →
  Leaves (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧ ((∀ r' ∈ z.runs, r'.sid ≠ some sd) →
      ∃ r₀ r₁ : Run F M, r.2.1.runs = z.runs ++ [r₀, r₁] ∧ ∀ P ∈ r₁.st.part, FalseBit a.2 Fpr key rq sd P →
        (r₀.st.failed = true ∨ r₁.st.failed = true) ∧ r.2.1.settled = z.settled ∧ r.2.2 = st ∨
        z.slips.count .dealerRel < r.2.1.slips.count .dealerRel))
    (play W ⟨plan.roles 0, true⟩ a s piece Fpr key (schedule (ownDealer D) plan z.runs.length) z st)

/-- **With no difference the dealer is honest, and the batch is delivered.** `dealerWith 0` is `dealer`. With a corrupt dealer
that runs it, the schedule delivers as in `Delivers`. So what stops the batch in the claims below is the false bit. -/
def ZeroDelivers : Prop :=
  (∀ (F : Field₂) (M : EtaMac) (A : Mat) (rq : Request) (s : Sid) (seedA seedB : Sid → Seed F M) (keyA keyB : ModPair),
    dealerWith 0 A rq s seedA seedB keyA keyB = dealer A rq s seedA seedB keyA keyB) ∧
  ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (Fpr : PairKey → Sid → Seed F M)
    (key : Party → PairKey) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (plan : Plan)
    (z : RState F M) (st : Protocol.State M),
  plan.Ok → (∀ x ∈ plan.old, InStock Fpr key z st plan.roles x) →
  Leaves (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧
      (Unused z sd → ok = true ∧ Delivered a.2 piece Fpr key rq sd z st r.2.1 r.2.2))
    (play W ⟨plan.roles 0, true⟩ a s piece Fpr key
      (schedule (ownDealer (dealerAdding 0 a.2 piece Fpr key)) plan z.runs.length) z st)

/-- **The signers take the parts of a dealer that adds `δ`.** Let `δ ≠ 0` touch only bits that the dealer sends; one flipped
bit is a case. On every path, if no earlier run holds the batch's name, both runs hold a part and equal digests, and
`E₂`'s part holds a false dealt bit. So the premise of `FalseBitFailsOrSlips` is met, past the MACs, the decoding of the
tags and the comparison of digests. -/
def FalseBitTaken : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (Fpr : PairKey → Sid → Seed F M)
    (key : Party → PairKey) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (plan : Plan)
    (δ : (side : Side) → Halves side) (z : RState F M) (st : Protocol.State M),
  z.takes (plan.roles 1) plan → z.takes (plan.roles 2) plan → OnPlan plan δ → δ ≠ 0 →
  Leaves (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ ((∀ r' ∈ z.runs, r'.sid ≠ some sd) →
      ∃ r₀ r₁ : Run F M, r.2.1.runs = z.runs ++ [r₀, r₁] ∧ r₀.st.part.isSome ∧ r₀.gs.isSome ∧ r₀.gs = r₁.gs ∧
        ∃ P ∈ r₁.st.part, FalseBit a.2 Fpr key rq sd P))
    (play W ⟨plan.roles 0, true⟩ a s piece Fpr key
      (schedule (ownDealer (dealerAdding δ a.2 piece Fpr key)) plan z.runs.length) z st)

/-- **The test of the dealer's proof refuses a false bit.** Let `δ ≠ 0` touch only bits that the dealer sends, in a first
batch: the states are empty, and the plan is well formed with no old nonce. Under random oracles, `E₂`'s run fails at `E₁`'s first
body, so that it takes no body and nothing joins signing, but for chance at most the bound of `Check.Sound` at the slots of
a lane of the dealer's proof. Over a field of `2^256` elements the bound is about `109 / 2^256`, or `2^-249.2`, for one nonce and
one attempt, and about `261 / 2^256`, or `2^-248.0`, for 64 of each (`Witness.Delivers` proves both sums of degrees, and a bound
below `2^-247` for every well-formed plan). -/
def FalseBitRefused : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (plan : Plan) (δ : (side : Side) → Halves side),
  plan.Ok → plan.old = [] → OnPlan plan δ → δ ≠ 0 →
  let W : World := .plain H expandA
  W.Pr ((fun r => ¬ ∃ r₀ r₁ : Run F M, r.2.1.runs = [r₀, r₁] ∧ r₁.st.failed = true ∧ r₁.st.theirs = [] ∧
      r.2.1.settled = [] ∧ r.2.2 = ⟨[], [], [], []⟩) <$>
    play W ⟨plan.roles 0, true⟩ a s piece Fpr key (schedule (ownDealer (dealerAdding δ a.2 piece Fpr key)) plan 0)
      (RState.init F M) ⟨[], [], [], []⟩) ≤ (Check.soundBound F.E (planShape ⟨plan, 0, 0⟩).sum).toReal
end Nunatak.Engine.Delivery
