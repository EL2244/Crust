import Nunatak.Engine.Statement.Wire
import Nunatak.Engine.Statement.Beside
/-! # Batches and signatures over the link as bytes

A bound on forgers of the byte game (`Statement.Wire`) holds as well for a game in which no body ever passes. This file states
that the schedules of `Statement.Delivers` and `Statement.Beside` deliver their batch when each body travels as bytes, and that
the batch then signs, whichever party is corrupt and sends the honest values, or if none is.

**Two honest signers.** The network runs the first steps of `Delivery.schedule`, gives each signer its part, and then carries
the bytes that one run answers to the other run, in turn (`schedule`). It asks the dealer if the dealer is honest, and else runs
Algorithm 6 itself on the dealer's seeds and pieces (`dealing`). The batch is delivered with true records (`Delivers`). As
controls, the network changes the MAC under the pad of the first body (`ChangedRefused`), or of the body at any count
(`ChangedLaterRefused`), and the signer that gets it refuses.

**Beside a corrupt signer.** The network holds one signer with its seed with the dealer and its records with the other
signer. It computes the digests and each body by the signers' own algorithm, wraps each body, and unwraps each answer
(`beside`). The batch is delivered to the honest signer with true records, and the corrupt signer holds the true tags, roundings
and masked high bits (`BesideDelivers`).

**A signature.** The *errand* is one batch with one nonce and one attempt as above, then the five steps of signing. A corrupt
signer computes its messages from its own pieces, from the tags in its part, and from the rounding and the masked high bits that
its exchange opened (`signBeside`). Under each corruption and on every path, the errand gives the attempt's signature if both
tests pass on the seeds of its batch under a whole challenge (`SignsOverBytes`). Some function in place of the PRF meets that
premise on every path (`PremiseHolds`). As a control, honest parties give no signature under a hash with no whole challenge
(`NeverSigns`).

**The games.** A game answers whether the forger won. Its *run* is the same program with its end left open (`RunsAreGames`), and
the second stage of the byte game's run is the program `play`, of which the claims on every path speak (`RunsArePlays`). The
*courier* is the forger that runs the errand. Under each corruption it gets a signature with positive chance, which the stock
verifier accepts and the log holds, in a run with no slip and no body that was not sent (`Reaches`). This holds in the byte game
for some function in place of the PRF, and with random records under the hidden keys for every function. A positive chance
alone does not tell a working step from a lucky one, and `SignsOverBytes` does.

**The form of the claims.** They hold for every code that meets the laws of `Code`, so for the layout of `Statement.Layout`. A
claim on every path holds whatever value each point of the engine's and the link's oracles takes, for every function in place
of the PRF and all pair keys. The byte game notes a slip on keys if two keys of hidden seeds meet, or one meets a key of the
forger. No party reads that note and it depends on the function, so the claims on every path leave it out (`butKeys`).

**Modelling choices, the model's and not the design's.** A corrupt signer sends the honest values and tests nothing that it
receives but the MAC of a body. As `E₁` it runs neither the rule of step 3 nor the checks of step 5, so a claim for each rule
at step 3 says nothing of the rule there. As `E₂` it releases step 4 with no test, also after a close. Its 32 bytes are any fixed
value. The model delivers in cases where the design refuses, and the claims say nothing of the design there: a plan that names
one old nonce at two places (`Plan.Ok` takes it), a signer with another batch in work, and an old nonce that is spent or busy, or that
fails a later check, at the dealer's part or before the last reply. Only the signers' bodies travel as bytes. Round 1, the
request with its tags and both parts of the dealer travel as values, and the part of `E₂` comes apart from the first message
of `E₁`, which frames it in the design. The other choices are those of `Statement.Wire`, `Statement.Delivers` and
`Statement.Beside`.

**What is not covered.** No claim gives a rate of signing. One point shows each positive chance. At that point the nonce, the
batch's name and the pads under the hidden keys are zero, and in the byte game the hidden keys equal the named ones. Nothing is
claimed for the design's PRF. No claim ties `play` to the game with random records. No control sends malformed bytes under a
true MAC (what the parser refuses is in `Statement.Layout`). `NeverSigns` has no corrupt party, so signing beside a corrupt signer
has no control of its own. Other orders of delivery, batches side by side, a second attempt,
the links of signing and of key generation, and all that `Statement.Wire` leaves out are left out here. -/
noncomputable section
namespace Nunatak.Engine.Wire.Carried
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine.Delivery
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-! ## The network -/
/-- A program of the network of the byte game. -/
abbrev ByteNet (W : World) (F : Field₂) (M : EtaMac) :=
  Prog ((W.Q ⊕ Call F M) ⊕ Wire.Ask F M) (Two (Two W.R (Call.Reply F M)) (Wire.Ask.Reply F M))
section Network
variable {W : World} {F : Field₂} {M : EtaMac} {L : ℕ}
/-- One ask of the byte game. -/
def ask (x : Wire.Ask F M) : ByteNet W F M x.Reply := call (R := Two (Two W.R (Call.Reply F M)) (Wire.Ask.Reply F M)) (.inr x)
/-- A call or an ask of the real game, passed on. The asks on the signers' link have no place in the byte game and get no
answer. The programs below make none of them. -/
def passOn : (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) → ByteNet W F M (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M) x)
  | .inl y => call (R := Two (Two W.R (Call.Reply F M)) (Wire.Ask.Reply F M)) (.inl y)
  | .inr (.start p) => ask (.pass (.start p) rfl)
  | .inr (.join p n) => ask (.pass (.join p n) rfl)
  | .inr (.adopt i n) => ask (.pass (.adopt i n) rfl)
  | .inr (.deal rq t t') => ask (.pass (.deal rq t t') rfl)
  | .inr (.sign x) => ask (.pass (.sign x) rfl)
  | .inr (.onlineKey i) => ask (.pass (.onlineKey i) rfl)
  | .inr (.part ..) | .inr (.body ..) | .inr (.relay ..) | .inr (.view ..) => pure none
  | .inr (.spoil _) => pure ()
/-- A program of the real game's network, run in the byte game. -/
def pass {α : Type} (p : Net W F M α) : ByteNet W F M α := p.via passOn

/-! ## Two honest signers -/
/-- The steps of `Delivery.schedule` up to the dealer's message: start, join, adopt, the name of the request, and the message. -/
def head (deal : Dealing W F M) (plan : Plan) (base : ℕ) : Net W F M (Option (Request × Sid × Message F M)) := do
  match ← Net.ask (.start plan) with
  | none => pure none
  | some n₁ =>
  match ← Net.ask (.join plan n₁) with
  | none => pure none
  | some (n₂, t₂) =>
  match ← Net.ask (.adopt base n₂) with
  | none => pure none
  | some t₁ =>
  let sd ← Net.hash (ask' (.sid ⟨plan, n₁, n₂⟩))
  (·.map fun m => (⟨plan, n₁, n₂⟩, sd, m)) <$> deal ⟨plan, n₁, n₂⟩ sd t₁ t₂
/-- At most `n` deliveries in turn: run `i` takes the bytes at hand, run `j` takes its answer, and so on. They stop when a run refuses or
no bytes are at hand, with the answer `false`, or when both runs are delivered, with the answer `true`. `other` says whether run `j` is
delivered already. -/
def carries : ℕ → ℕ → ℕ → Bool → Option Bytes → ByteNet W F M Bool
  | n + 1, i, j, other, some x => do
    match ← ask (.bytes i x) with
    | none => pure false
    | some (y, done) => if done ∧ other then pure true else carries n j i done y
  | _, _, _, _, _ => pure false
/-- `k` deliveries in turn with no change, to run `i` first, then one delivery of the bytes at hand with `change` applied. The answer
says whether the run that got the changed bytes took them. It is `false` too if no bytes are at hand before that. -/
def changedAt (change : Bytes → Bytes) : ℕ → ℕ → ℕ → Option Bytes → ByteNet W F M Bool
  | 0, i, _, some x => Option.isSome <$> ask (.bytes i (change x))
  | k + 1, i, j, some x => do changedAt change k j i ((← ask (.bytes i x)).bind (·.1))
  | _, _, _, none => pure false
/-- A batch whose two runs get the numbers `base` and `base + 1`: the first steps, both parts, and the deliveries `tail` on the first
bytes of `E₁`. It returns the request, its name and the answer of `tail`, or `none` if a signer refuses the plan or the dealer the
request. -/
def scheduleWith (tail : Option Bytes → ByteNet W F M Bool) (deal : Dealing W F M) (plan : Plan) (base : ℕ) :
    ByteNet W F M (Option (Request × Sid × Bool)) := do
  match ← pass (head deal plan base) with
  | none => pure none
  | some (rq, sd, one, two) =>
  let first ← ask (.part base (.inl one.1) one.2)
  let _ ← ask (.part (base + 1) (.inr two.1) two.2)
  let ok ← tail (first.bind (·.1))
  pure (some (rq, sd, ok))
/-- **The schedule over bytes**: the first steps, both parts, and at most 43 deliveries of bytes in turn, to `E₂` first. The network
applies `change` to the first bytes. The answer says whether both runs were delivered. -/
def schedule (change : Bytes → Bytes) (deal : Dealing W F M) (plan : Plan) (base : ℕ) :
    ByteNet W F M (Option (Request × Sid × Bool)) :=
  scheduleWith (fun first => carries 43 (base + 1) base false (first.map change)) deal plan base
/-- How the network gets the dealer's message under the given roles: by Algorithm 6 on the seeds `A` and `B` and the pieces `A` and `B`
of the key if the dealer is corrupt, and else from the honest dealer. -/
def dealing (c : Corruption) (A : Mat) (piece : Party → ModPair) (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey)
    (roles : Roles) : Dealing W F M :=
  if c.At roles 0 then ownDealer fun rq sd => dealer A rq sd (seedOf F M Fpr key roles 0) (seedOf F M Fpr key roles 1)
    (keyPieceAt piece roles 0) (keyPieceAt piece roles 1)
  else askDealer
/-- Adds `d` to the last 32 bytes, which carry the MAC under the pad. -/
def shiftMac (d : Tag) (x : Bytes) : Bytes :=
  List.zipWith (· ^^^ ·) x (List.replicate (x.length - 32) 0 ++ List.ofFn d)

/-! ## Beside a corrupt signer -/
section Beside
variable (C : Code F M L) (I : Inputs F M) (P : Part F M) (gs : Fin 6 → B64) (pads : Sid → Pads L)
/-- The corrupt signer's link to the honest one, after the exchange `st`. -/
def linkOf (st : RunState F M) : View F := ⟨I.sid, I.me, I.rq.plan, gs, st.mine, st.theirs, true⟩
/-- The corrupt signer unwraps the bytes that the honest signer answered, if any, and notes their body. -/
def hear (st : RunState F M) : Option Bytes → ByteNet W F M (RunState F M)
  | none => pure st
  | some y => (fun b => { st with theirs := st.theirs ++ b.toList }) <$>
      unwrap C (fun y => ask (.hash y)) (I.seedC I.sid).exchangeMac (fun name i j => pure (pads name i j)) (linkOf I gs st) y
/-- At most `n` bodies of the corrupt signer to run `i`, each its next body, wrapped. They stop when the run refuses, with the
answer `false`, or when it is delivered, with the answer `true`. The corrupt signer's exchange is returned too. -/
def bodies (i : ℕ) : ℕ → RunState F M → ByteNet W F M (Bool × RunState F M)
  | 0, st => pure (false, st)
  | n + 1, st => do
    let b ← pass (Net.hash (I.nextBody P st))
    let x ← wrap C (fun y => ask (.hash y)) (I.seedC I.sid).exchangeMac (fun name i j => pure (pads name i j)) (linkOf I gs st) b
    match ← ask (.bytes i x) with
    | none => pure (false, st)
    | some (y, done) => do
      let st ← hear C I gs pads { st with mine := st.mine ++ [b] } y
      if done then pure (true, st) else bodies i n st
end Beside
/-- The steps of `Delivery.beside` up to the dealer's message: the opening, the name of the request, and the message. -/
def headBeside (me : Signer) (seedD : Sid → Seed F M) (n : B32) (plan : Plan) (i : ℕ) :
    Net W F M (Option (Request × Sid × Message F M)) := do
  match ← opening me n plan i with
  | none => pure none
  | some (rq, t) =>
  let sd ← Net.hash (ask' (.sid rq))
  let own := (seedD sd).requestTag me
  (·.map fun m => (rq, sd, m)) <$> Net.ask (.deal rq (if me = 0 then own else t) (if me = 0 then t else own))
/-- What a corrupt signer holds after a batch: its inputs, its part and its exchange. -/
abbrev Held (F : Field₂) (M : EtaMac) := Inputs F M × Part F M × RunState F M
/-- **The schedule over bytes beside the corrupt signer `me`**, which holds the seeds `seedD` (with the dealer), the records `recC`
(with the other signer), the roundings `g` of old nonces and the bytes `n`. The honest signer's run gets the number `i`. The steps are
the first steps, the corrupt signer's own part and digests, the honest signer's part, and at most 22 bodies. It returns whether
the honest run was delivered and what the corrupt signer holds, or `none` if the plan or the request is refused. -/
def beside (C : Code F M L) (me : Signer) (A : Mat) (seedD : Sid → Seed F M) (recC : Sid → Record F M L)
    (g : ℕ → Vec 5 (ZMod 8)) (n : B32) (plan : Plan) (i : ℕ) : ByteNet W F M (Option (Bool × Held F M)) := do
  match ← pass (headBeside me seedD n plan i) with
  | none => pure none
  | some (rq, sd, one, two) =>
  let I : Inputs F M := ⟨A, rq, sd, me, seedD, fun s => (recC s).1, g⟩
  let P : Part F M := if me = 0 then .inl ((one.1 - (seedD sd).padOne).restrict rq)
    else .inr ((two.1 - (seedD sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq)
  let first ← ask (.part i (if me = 0 then .inr two.1 else .inl one.1) (if me = 0 then two.2 else one.2))
  let gs ← pass (Net.hash (I.digests P))
  let st ← hear C I gs (fun s => (recC s).2) ⟨some P, [], [], false⟩ (first.bind (·.1))
  let (ok, st) ← bodies C I P gs (fun s => (recC s).2) i 22 st
  pure (some (ok, I, P, st))
/-- **The five steps beside a corrupt signer**, on the first attempt and the first nonce of a first batch, under the public key
`pk` and the pieces `piece` of the key, of which it reads its own two. The signer's values are its pieces of the nonce and of the
attempt, its `η`, the tags in its part, and `g` and `ŵ₁` as its exchange opened them. As `E₁` it sends steps 1 and 3 and builds the
signature from step 4. As `E₂` it sends steps 2 and 4, and the signature is what the honest `E₁` outputs. It sends the honest
values and runs none of the tests of its role. -/
def signBeside (W : World) (pk : Key) (piece : Party → ModPair) (h : Held F M) (msg : Bytes) : Net W F M (Option Sig) := do
  let (I, P, st) := h
  let seed (K : Piece) : Seed F M := if K = 2 then I.seedC I.sid else I.seedD I.sid
  let eta := (I.seedD I.sid).eta 0
  let tags := (Part.tags F M P).getD 0
  let challenge (other : Eta) : Net W F M Challenge := (do
    let w1 := I.w1Hat st 0 - eta - other
    pure (w1, ← challengeOf W.hash (← digest W.hash (.of pk.1 pk.2) msg) w1) : W.Prog _).via fun y =>
      call (R := Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) (.inl (.inl y))
  let v (ch : Challenge) (K : Piece) : ModPair := responsePiece pk.1.2 (I.gFresh st 0) K ((seed K).nonce 0) ((seed K).attempt 0)
    ch.2.2 (keyPieceAt piece I.rq.plan.roles K)
  let tag (ch : Challenge) : Protocol.Tag := (tags.2 0).1 + (tags.2 0).2.1 + combine ch.2.2 tags.1
  if I.me = 0 then
    match ← Net.ask (.sign (.step2 0 msg (eta, (tags.2 0).2.2))) with
    | none => pure none
    | some (other, _, hi) =>
    let ch ← challenge other
    match ← Net.ask (.sign (.step4 0 (v ch 0, tag ch))) with
    | some (some (lo, psi, _, u, mask)) => pure (some (assemble pk.1.2 pk.2 (I.gFresh st 0) ch
        (v ch 0 + (psi, joinBits hi lo) + v ch 2) (fun K => dither ((seed K).nonce 0)) (fun K => (seed K).attempt 0) u mask))
    | _ => pure none
  else
    match ← Net.ask (.sign (.step1 0 msg)) with
    | none => pure none
    | some (other, _) =>
    let ch ← challenge other
    let _ ← Net.ask (.sign (.step3 0 (eta, (tags.2 0).2.2, topBits (v ch 1).2)))
    Option.join <$> Net.ask (.sign (.step5 0 (some (lowBits7 (v ch 1).2, (v ch 1).1, tag ch, dither ((seed 1).nonce 0),
      maskOf ((seed 1).attempt 0)))))

/-! ## Delivery -/
/-- The engine's state without its slips on keys. -/
def butKeys (z : RState F M) : RState F M := { z with slips := z.slips.filter fun k => decide (k ≠ SlipKind.key) }
/-- What a corrupt signer holds after a batch is **true** to the state `z'` of the engine, and to the records that joined signing
between its states `st` and `st'`. -/
structure HoldsTrue (h : Held F M) (z' : RState F M) (st st' : Protocol.State M) : Prop where
  /-- Its bodies are those that the last run took, and it holds those that this run sent. -/
  bodies : ∃ r ∈ z'.runs.getLast?, h.2.2.mine = r.st.theirs ∧ h.2.2.theirs = r.st.mine
  /-- For each fresh nonce, its halves and the other signer's open the rounding on record. -/
  rounding : ∀ k : Fin cap, k.val < h.1.rq.plan.fresh →
    ∃ n ∈ st'.nonces[st.nonces.length + k.val]?, h.1.gFresh h.2.2 k = n.g
  /-- For each attempt, the halves open the masked high bits on record, and its part holds its key tags and its tags on record. -/
  attempt : ∀ a : Fin cap, a.val < h.1.rq.plan.attempts.length →
    ∃ t ∈ st'.attempts[st.attempts.length + a.val]?, h.1.w1Hat h.2.2 a = t.maskedW1 ∧
      ∃ tags ∈ Part.tags F M h.2.1, tags.1 = t.batch.keyTag h.1.me ∧ tags.2 a = t.tag h.1.me
/-- A program of the network against the honest parties with the link as bytes, as in the second stage of the byte game under
the pair keys `key` (`RunsArePlays`), from the states `z` and `st`. It returns the program's result, both last states, and
whether a link between two honest signers passed a body that was not sent. -/
def play [EarlyRule] (W : World) (c : Corruption) (C : Code F M L) (Fw : PairKey → Sid → Record F M L) (key : Party → PairKey)
    (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) {α : Type} (p : ByteNet W F M α) (z : RState F M) (st : RandState F M) :
    W.Prog (α × (RState F M × RandState F M) × Prop) :=
  let R := Two (Two W.R (Call.Reply F M)) Hash.Reply
  aside (ν F M) (aside Hash.ν (p.serve
    (host C (hook W c Fw (fun y => call (R := R) (.inl y)) (fun p sd => pure (Fw (key p) sd).1) a s piece key)
      (fun y => call (R := R) (.inr y)) (fun p name i j => pure ((Fw (key p) name).2 i j)) a.2 c piece) ((z, st), False)))
end Network

/-- **Two honest signers deliver a batch over bytes**, with an honest dealer or a corrupt one that follows Algorithm 6. Take any
states and a well-formed plan whose old nonces are in stock. On every path the schedule returns a request on this plan with
its name. If the engine had not met that name, both runs are delivered, the batch joins signing with true records
(`Delivered`, apart from slips on keys), and each body that passed a link was sent there. -/
def Delivers : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Code F M L)
    (Fw : PairKey → Sid → Record F M L) (key : Party → PairKey) (c : Corruption) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (plan : Plan) (z : RState F M) (st : RandState F M),
  (∀ i, ¬ c.At plan.roles (roleOf i)) → plan.Ok → (∀ x ∈ plan.old, InStock (seeds Fw) key z st.proto plan.roles x) →
  Leaves (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧ (Unused z sd → ok = true ∧
      Delivered a.2 piece (seeds Fw) key rq sd (butKeys z) st.proto (butKeys r.2.1.1) r.2.1.2.proto ∧ ¬ r.2.2))
    (play W c C Fw key a s piece (schedule id (dealing c a.2 piece (seeds Fw) key plan.roles) plan z.runs.length) z st)

/-- **Control: a changed MAC is refused.** With the same premises, let the network add `d ≠ 0` to the last 32 bytes of `E₁`'s first
body. On every path, if the engine had not met the batch's name, `E₂`'s run fails with no body taken, and nothing joins signing.
The claim is for this change alone. Other changes meet a new point of the MAC, which `Wire.Realizes` bounds. -/
def ChangedRefused : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Code F M L)
    (Fw : PairKey → Sid → Record F M L) (key : Party → PairKey) (c : Corruption) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (plan : Plan) (z : RState F M) (st : RandState F M) (d : Tag),
  (∀ i, ¬ c.At plan.roles (roleOf i)) → plan.Ok → (∀ x ∈ plan.old, InStock (seeds Fw) key z st.proto plan.roles x) → d ≠ 0 →
  Leaves (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ (Unused z sd → ok = false ∧
      (∃ r₀ r₁ : Run F M, r.2.1.1.runs = z.runs ++ [r₀, r₁] ∧ r₁.st.failed = true ∧ r₁.st.theirs = []) ∧
      r.2.1.1.settled = z.settled ∧ r.2.1.2.proto = st.proto))
    (play W c C Fw key a s piece (schedule (shiftMac d) (dealing c a.2 piece (seeds Fw) key plan.roles) plan z.runs.length) z st)

/-- **Control: a changed MAC is refused at any count.** With the same premises, let the network carry `k` bodies in turn and add
`d ≠ 0` to the last 32 bytes of the next, for any `k` below the count of bodies of the exchange (43, or 27 with no fresh nonce).
On every path, if the engine had not met the batch's name, the run that gets these bytes (`E₂`'s for even `k`, else `E₁`'s) has
taken all bodies before them, fails and is not delivered. Nothing joins signing unless the changed body is the last one: `E₁` is
delivered before it, and the batch joins signing then (by reading of `RState.ready`; the claim does not state it). -/
def ChangedLaterRefused : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Code F M L)
    (Fw : PairKey → Sid → Record F M L) (key : Party → PairKey) (c : Corruption) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (plan : Plan) (z : RState F M) (st : RandState F M) (d : Tag) (k : ℕ),
  (∀ i, ¬ c.At plan.roles (roleOf i)) → plan.Ok → (∀ x ∈ plan.old, InStock (seeds Fw) key z st.proto plan.roles x) → d ≠ 0 →
  k < bodyCount plan 0 + bodyCount plan 1 →
  Leaves (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ (Unused z sd → ok = false ∧
      (∃ r₀ r₁ : Run F M, r.2.1.1.runs = z.runs ++ [r₀, r₁] ∧ let last := if Even k then r₁ else r₀
        last.st.failed = true ∧ last.done = false ∧ last.st.theirs.length = k / 2) ∧
      (k + 1 < bodyCount plan 0 + bodyCount plan 1 → r.2.1.1.settled = z.settled ∧ r.2.1.2.proto = st.proto)))
    (play W c C Fw key a s piece (scheduleWith (changedAt (shiftMac d) k (z.runs.length + 1) z.runs.length)
      (dealing c a.2 piece (seeds Fw) key plan.roles) plan z.runs.length) z st)

/-- **A batch beside a corrupt signer that sends the honest values is delivered over bytes.** Let signer `me` be corrupt. Take any
states and a plan that the honest signer can run. On every path the schedule returns what the corrupt signer holds, with a
request on this plan. If the engine had not met its name, the honest run is delivered, the batch joins signing with true
records (`DeliveredTo`, apart from slips on keys), and what the corrupt signer holds is true to them (`HoldsTrue`). -/
def BesideDelivers : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Code F M L)
    (Fw : PairKey → Sid → Record F M L) (key : Party → PairKey) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (me : Signer) (n : B32) (plan : Plan) (z : RState F M) (st : RandState F M),
  Runs (seeds Fw) key z st.proto plan (1 - me) →
  Leaves (fun r => ∃ ok h, r.1 = some (ok, h) ∧ h.1.rq.plan = plan ∧ h.1.me = me ∧ (Unused z h.1.sid → ok = true ∧
      DeliveredTo (seeds Fw) key a.2 piece (1 - me) h.1.rq h.1.sid (butKeys z) st.proto (butKeys r.2.1.1) r.2.1.2.proto ∧
      HoldsTrue h r.2.1.1 st.proto r.2.1.2.proto))
    (play W ⟨plan.roles (roleOf me), true⟩ C Fw key a s piece
      (beside C me a.2 (seedOf F M (seeds Fw) key plan.roles (pieceOf me)) (Fw (key (plan.roles 0)))
        (trueRoundings (seeds Fw) key plan) n plan z.runs.length) z st)

/-! ## The runs and the courier -/
/-- The end of a run: the stock verifier's verdict on the forger's output, that output, the log of signing, the slips, and
whether a link passed a body that was not sent. -/
structure End where (accepted : Prop) (msg : Bytes) (sig : Sig) (log : Log) (slips : List SlipKind) (unsent : Prop)
/-- The test of the byte game: a forgery, ordinary or strong, a slip, or a body that was not sent. -/
def End.won (strong : Bool) (e : End) : Prop :=
  (e.accepted ∧ if strong then (e.msg, some e.sig) ∉ e.log else e.msg ∉ e.log.map Prod.fst) ∨ e.slips ≠ [] ∨ e.unsent
/-- The output is a signature that the stock verifier accepts and that an opened attempt gave, no slip came, and each body that
passed a link was sent. So the game does not count the run as won. -/
def End.signed (e : End) : Prop := e.accepted ∧ (e.msg, some e.sig) ∈ e.log ∧ e.slips = [] ∧ ¬ e.unsent
section Runs
variable {F : Field₂} {M : EtaMac} {L : ℕ} [EarlyRule] (W : World) (c : Corruption) (C : Code F M L)
  (Fw : PairKey → Sid → Record F M L) (B : Forger F M W)
/-- `Wire.play` with its end left open. -/
def run {Q : Type} {R : Q → Type} (lift : (y : W.Q ⊕ Call F M) → Prog Q R (Two W.R (Call.Reply F M) y))
    (hash : (y : Hash) → Prog Q R y.Reply) (seed : Party → Sid → Prog Q R (Seed F M))
    (pad : Party → Sid → Signer → Fin 1025 → Prog Q R (Fin L → Fin 256)) : Prog Q R End := do
  let a ← W.matrix.via fun y => lift (.inl y); let s ← sample Stock.key
  let (named, keys, x) ← (B.first (a, image a.2 s)).via fun y => lift (.inl y)
  let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
  let pads (p : Party) (name : Sid) (i : Signer) (j : Fin 1025) : Prog Q R (Fin L → Fin 256) :=
    if hiddenKey c p then pad p name i j else pure ((Fw (keys p) name).2 i j)
  let ((m, σ), ((z, st), f)) ← (B.rest x).serve (host C (hook W c Fw lift seed a s piece keys) hash pads a.2 c piece)
    ((RState.init F M, RandState.init), False)
  let ok ← (accepts W.hash 55 (.of a (image a.2 s)) m σ).via fun y => lift (.inl y)
  pure ⟨ok, m, σ, st.proto.log, z.slips, f⟩
/-- The run of the byte game. -/
def realRun : W.Prog End := aside (ν F M) (aside Hash.ν do
  let k ← sample (unif (Party → PairKey))
  run W c C Fw B (fun y => call (Sum.inl y)) (fun y => call (Sum.inr y)) (fun p sd => pure (Fw (k p) sd).1)
    fun p name i j => pure ((Fw (k p) name).2 i j))
/-- The run of the byte game in which the records of the keys that the adversary lacks are random. -/
def randomRun : W.Prog End :=
  let R := Two (Two (Two W.R fun _ : Party × Sid => Record F M L) (Call.Reply F M)) Hash.Reply
  let record (p : Party) (s : Sid) : Prog _ R (Record F M L) := call (R := R) (.inl (.inl (.inr (p, s))))
  aside (fun _ => unif (Record F M L)) (aside (ν F M) (aside Hash.ν (run W c C Fw B
    (fun | .inl y => call (R := R) (.inl (.inl (.inl y))) | .inr y => call (R := R) (.inl (.inr y))) (fun y => call (R := R) (.inr y))
    (fun p s => (·.1) <$> record p s) fun p name i j => (·.2 i j) <$> record p name)))
omit [EarlyRule] in
/-- **The errand**: one batch and the five steps, on the plan with one fresh nonce and one attempt. It reads the pieces `named` and the
records under the keys `keys` only where the corrupt party holds them. -/
def errand (pk : Key) (named : Party → ModPair) (keys : Party → PairKey) (roles : Roles) (n : B32) (msg : Bytes) :
    ByteNet W F M (Option Sig) :=
  let plan : Plan := ⟨roles, 1, [], [0]⟩
  if h : ∃ me, c.At roles (roleOf me) then do
    match ← beside C h.choose pk.1.2 (seedOf F M (seeds Fw) keys roles (pieceOf h.choose)) (Fw (keys (roles 0))) 0 n plan 0 with
    | none => pure none
    | some (_, held) => pass (signBeside W pk named held msg)
  else do
    let _ ← schedule id (dealing c pk.1.2 named (seeds Fw) keys roles) plan 0
    pass (Net.signing (deliver W msg 0 0 0))
omit [EarlyRule] in
/-- **The courier.** It names the pieces `named` and the pair keys `keys`, runs its errand, and outputs the signature, or a triple
with an empty commitment hash, which the verifier refuses, if there is none. -/
def courier (named : Party → ModPair) (keys : Party → PairKey) (roles : Roles) (n : B32) (msg : Bytes) : Forger F M W where
  σ := Key
  first pk := pure (named, keys, pk)
  rest pk := (fun σ => (msg, σ.getD ⟨[], 0, fun _ => false⟩)) <$> errand W c C Fw pk named keys roles n msg
end Runs

/-- **A batch over bytes signs, under each corruption.** Take any corruption, rule at step 3, hash, code, function in place of
the PRF, pair keys and short key with its pieces, and let the errand name the pieces and keys that the corrupt party holds. On
every path from the empty states, one batch joins signing and no link between honest signers passes a body that was not sent.
If both tests pass on the seeds at that batch's name and the challenge has its 49 nonzero coefficients, the errand outputs the
attempt's signature, the stock verifier accepts it, and the log holds it. This is `Delivery.DeliversAndSigns` over bytes, with a
corrupt party that sends the honest values. The claim gives no chance that the tests pass, and it leaves the slips out. -/
def SignsOverBytes : Prop := ∀ [E : EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (L : ℕ)
    (C : Code F M L) (Fw : PairKey → Sid → Record F M L) (key keys : Party → PairKey) (c : Corruption) (a : Rho × Mat) (s : Pair)
    (piece named : Party → ModPair) (roles : Roles) (n : B32) (msg : Bytes),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
  (∀ p, ¬ hiddenKey c p → named p = piece p ∧ keys p = key p) →
  let W : World := .plain H expandA
  Leaves (fun r => ¬ r.2.2 ∧ ∃ sd, r.2.1.1.settled = [sd] ∧
      let X : Piece → NoncePiece := fun K => (seedOf F M (seeds Fw) key roles K sd).nonce 0
      let P : Piece → AttemptPiece := fun K => (seedOf F M (seeds Fw) key roles K sd).attempt 0
      ∀ J σ, PassesBoth E H a s piece roles J X P msg σ → Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P)) →
        r.1 = some σ ∧ accepts W.hash 55 (.of a (image a.2 s)) msg σ = pure True ∧ (msg, some σ) ∈ r.2.1.2.proto.log)
    (play W c C Fw key a s piece (errand W c C Fw (a, image a.2 s) named keys roles n msg) (RState.init F M) RandState.init)
/-- **The premise of `SignsOverBytes` holds on every path for some function.** Take a named rule at step 3, three pair keys that
differ, and a short key under which the challenge of the message at `w₁ = 0` is whole (`Witness.Reaches` shows one under
SHAKE256). For some function in place of the PRF, the seeds at every name pass both tests under a whole challenge, with one
signature. The stock verifier accepts it, and the errand outputs it on every path, under each corruption. -/
def PremiseHolds : Prop := ∀ [E : EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (L : ℕ)
    (C : Code F M L) (key : Party → PairKey) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (roles : Roles) (msg : Bytes),
  E.Named → Injective key → size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
  Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) 0) →
  let W : World := .plain H expandA
  ∃ (Fw : PairKey → Sid → Record F M L) (J : Piece) (σ : Sig), (∀ sd,
      let X : Piece → NoncePiece := fun K => (seedOf F M (seeds Fw) key roles K sd).nonce 0
      let P : Piece → AttemptPiece := fun K => (seedOf F M (seeds Fw) key roles K sd).attempt 0
      PassesBoth E H a s piece roles J X P msg σ ∧ Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P))) ∧
    accepts W.hash 55 (.of a (image a.2 s)) msg σ = pure True ∧ ∀ c n, Leaves (fun r => r.1 = some σ)
      (play W c C Fw key a s piece (errand W c C Fw (a, image a.2 s) piece key roles n msg) (RState.init F M) RandState.init)
/-- **Control.** Under the hash whose every byte is 255 no challenge is whole. There, with no corrupt party, the errand outputs no
signature on any path, for any rule at step 3 and any function in place of the PRF. -/
def NeverSigns : Prop := ∀ [EarlyRule] (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Code F M L)
    (Fw : PairKey → Sid → Record F M L) (key keys : Party → PairKey) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece named : Party → ModPair) (roles : Roles) (n : B32) (msg : Bytes),
  let W : World := .plain (fun _ _ => 255) expandA
  Leaves (fun r => r.1 = none) (play W ⟨p, false⟩ C Fw key a s piece
    (errand W ⟨p, false⟩ C Fw (a, image a.2 s) named keys roles n msg) (RState.init F M) RandState.init)

/-- **The games are tests on the runs.** For every forger and corruption, the byte game and its form with random records (the
second game of its PRF term) are their runs followed by the test `End.won`. -/
def RunsAreGames : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Code F M L) (c : Corruption)
    (Fw : PairKey → Sid → Record F M L) (strong : Bool) (B : Forger F M W),
  game W c C Fw strong B = End.won strong <$> realRun W c C Fw B ∧
    aside (fun _ => unif (Record F M L)) (openProg W c C Fw strong B) = End.won strong <$> randomRun W c C Fw B
/-- **The second stage of the byte game is `play`.** For every forger and corruption, the run of the byte game draws the hidden
keys, the matrix and the key, runs the forger's first stage, then `play` on its second stage from the empty states, and then the
verifier. The pair keys are the drawn ones where the adversary lacks the key, and the named ones elsewhere. -/
def RunsArePlays : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Code F M L) (c : Corruption)
    (Fw : PairKey → Sid → Record F M L) (B : Forger F M W),
  realRun W c C Fw B = do
    let k ← sample (unif (Party → PairKey))
    let a ← W.matrix; let s ← sample Stock.key
    let (named, keys, x) ← B.first (a, image a.2 s)
    let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
    let key (p : Party) : PairKey := if hiddenKey c p then k p else keys p
    let ((m, σ), ((z, st), f)) ← play W c C Fw key a s piece (B.rest x) (RState.init F M) RandState.init
    let ok ← accepts W.hash 55 (.of a (image a.2 s)) m σ
    pure ⟨ok, m, σ, st.proto.log, z.slips, f⟩
/-- The courier gets a signature with positive chance, under each corruption and each named rule at step 3, and for all fields,
codes, pieces and roles: in the byte game for three named keys that differ and some function in place of the PRF, and with
random records for all keys and every function. That the keys differ serves the proof, whose point has hidden keys equal to the
named ones. With no corrupt party the game reads no named key. -/
def ReachesAt (H : Bytes → Out) (expandA : Rho → Mat) (msg : Bytes) : Prop := ∀ [E : EarlyRule] (F : Field₂) (M : EtaMac) (L : ℕ)
    (C : Code F M L) (c : Corruption) (named : Party → ModPair) (keys : Party → PairKey) (roles : Roles) (n : B32), E.Named →
  let W : World := .plain H expandA
  (Injective keys → ∃ Fw, 0 < W.Pr (End.signed <$> realRun W c C Fw (courier W c C Fw named keys roles n msg))) ∧
    ∀ Fw, 0 < W.Pr (End.signed <$> randomRun W c C Fw (courier W c C Fw named keys roles n msg))
/-- **A run over bytes reaches a signature**, for every hash, ExpandA and message such that, under some seed and stock key, the
challenge of the message at `w₁ = 0` has its 49 nonzero coefficients. No rate is claimed. -/
def Reaches : Prop := ∀ H expandA msg, (∃ rho, ∃ s ∈ Stock.key.support,
  Whole (cOf H (fixedMu H (.of (rho, expandA rho) (image (expandA rho) s)) msg) 0)) → ReachesAt H expandA msg
end Nunatak.Engine.Wire.Carried
