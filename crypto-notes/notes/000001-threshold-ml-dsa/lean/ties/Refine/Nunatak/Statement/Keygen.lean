import Refine.Nunatak.Statement.KeygenCalls
/-!
# Key generation: src/keygen.rs against the model's honest party

A Keygen of the crate holds a state of the model's party (Holds). On every input, advance and finish take the step of the
model's party (PState.step) on the message that the bytes name, after the link has taken off the pads and checked the tags:
the reply is the bytes of the model's messages under the link, the new state holds the model's new state, and the call aborts
exactly when the link refuses or the model's party stops, with the kind that refusal names. finish gives the model's share,
which Party.from_share takes into the relation of signing (Tracks). Three parties that run advance, with relay between
them, end with shares of one key whose coefficients lie in [-4, 4], if ML-KEM takes their keys and decapsulation gives the encapsulated secret.

new takes the party's own seed, and advance is a step. Both are private, and the public calls of Listed, Bound and Keygen wrap
them: Statement.KeygenBind ties these calls to them, and carries the honest run over.
The link pads and tags each body from round 2 on. The model carries plain bodies, so the link is stated here on bytes (sealed,
opened). Statement.Import covers split and the import of a stock key. Not covered: the security of KMAC, SHA-3 and ML-KEM,
copies of a party's state, timing, and erasure. No bound of the model's game is carried to the code here.
-/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open nunatak (Abort)
open Mldsa (read)

variable (H : Hashes) (own : Bytes)
abbrev State := PState field (kem H)
abbrev Program := PProg field (kem H)
/-- A party of the real game reads its own pieces of ρ and t. -/
abbrev noExt : Over := fun _ => none

/-! ## What a party knows of the proofs -/

variable {H} in
/-- The party's final of proof p, which the party in role p proves. -/
def finalAt (st : State H) (p : Fin 3) : Program H (Final field) :=
  match st.role, p with
  | 0, 1 => st.dealerFinal₁
  | 0, 2 => st.dealerFinal₂
  | 1, 0 => st.firstFinal₀
  | 1, 2 => st.firstFinal₂
  | 2, 0 => st.secondFinal₀
  | 2, 1 => st.secondFinal₁
  | _, _ => failure

/-! ## The link -/

/-- What the receiver's tag of the body from i in round r reads before the body: a signer's digest of the dealing, which heads
its first body to the other signer, and the receiver's digests of the proof whose final the message carries. -/
def prefixOf (st : State H) (r : ℕ) (i : Party) (body : Bytes) : Bytes :=
  let role := st.roles.symm i
  (if role = 0 then [] else if st.role ≠ 0 ∧ r = role.val + 1 then body.take 64 else (run H own (st.delta role)).elim [] str64) ++
  ((finalOf r role st.role).bind fun p => run H own (st.myDigests p)).elim [] chainBytes
/-- The tag: the MAC under a key of one use of the two ends' pair key, for the place 3 r + i, on data. -/
def tagOn (st : State H) (r : ℕ) (i j : Party) (data : Bytes) : Bytes :=
  .ofFn (H.mac (oneUse H (str32 (st.keys (third i j))) (str64 st.sid) "link" (3 * r + i)) (label "link") data)
/-- The bytes x XOR the pad that the tag names. -/
def padded (st : State H) (r : ℕ) (i j : Party) (tag x : Bytes) : Bytes :=
  x.mapIdx fun n b => b ^^^ H.str (str32 (st.keys (third i j))) (H.sha (str64 st.sid ++ tag)) (label "pad") (3 * r + i) n
section Link
variable (pre : ℕ → Party → Bytes → Bytes) (length : ℕ → Party → Party → ℕ)
/-- The reply of round r: one broadcast in rounds 0 and 1, and after them each body padded and tagged, by receiver. The tag
reads the heads before the body. -/
def sealed (st : State H) (r : ℕ) (out : Outbox field (kem H)) : Bytes :=
  if r < 2 then (out (st.me + 1)).elim [] (msgBytes H) else (List.finRange 3).flatMap fun j => (out j).elim [] fun m =>
    let tag := tagOn H st r st.me j (headBytes H m ++ msgBytes H m)
    padded H st r st.me j tag (msgBytes H m) ++ tag
/-- The plain bytes of each sender in an input: Order unless the round's number heads it (nothing at round 0), Malformed for
another length, and Mac unless each tag holds on pre and the body. -/
def openWith (st : State H) (x : Bytes) : Except Abort (Party → Bytes) :=
  if st.stage = 0 then (if x = [] then .ok fun _ => [] else .error .Order) else
  let r := st.stage - 1
  let len (i : Party) := length r i st.me
  let message (i : Party) := (x.drop (1 + ∑ k with k < i, len k)).take (len i)
  let tag (i : Party) := (message i).drop (len i - 32)
  let plain (i : Party) := padded H st r i st.me (tag i) ((message i).take (len i - 32))
  if (x.head?.map Fin.val) ≠ some st.stage then .error .Order
  else if x.length ≠ 1 + ∑ i, len i then .error .Malformed
  else if r < 2 then .ok message
  else if ∀ i, 0 < len i → tag i = tagOn H st r i st.me (pre r i (plain i) ++ plain i) then .ok plain else .error .Mac
/-- The inputs that relay makes of the three replies of round r: the next round's number, then the messages to each party. -/
def relayWith (last r : ℕ) (replies : List Bytes) : Except Abort (List Bytes) :=
  let len := length r
  if last ≤ r then .error .Order
  else if replies.length ≠ 3 ∨ ∃ i : Party, (replies[i.val]!).length ≠ (if r < 2 then len i (i + 1) else ∑ j, len i j) then
    .error .Malformed
  else .ok ((List.finRange 3).map fun j => .ofNat 256 (r + 1) :: (List.finRange 3).flatMap fun i =>
    ((replies[i.val]!).drop (if r < 2 then 0 else ∑ k with k < j, len i k)).take (len i j))
/-- The length of the message from party i to party j in round r, and 0 for a number that names no party. -/
def between (r i j : ℕ) : ℕ := if h : i < 3 ∧ j < 3 then length r ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
/-- The length of the reply of party i in round r. -/
def outbound (r i : ℕ) : ℕ :=
  if h : i < 3 then (if r < 2 then length r ⟨i, h⟩ (⟨i, h⟩ + 1) else ∑ j, length r ⟨i, h⟩ j) else 0
end Link
def opened (st : State H) := openWith H (prefixOf H own st) (messageLength st.roles) st
def relayed (ρ : Roles) := relayWith (messageLength ρ) 9

/-! ## The state -/

/-- The program gives a value that meets P. -/
def Is {α : Type} (prog : Program H α) (P : α → Prop) : Prop := ∃ v ∈ run H own prog, P v
def IsPiece (l : List U32) (s : ModPair) : Prop := Below q l (pairVals s)
def IsFinal (a : Std.Array nunatak.field.Fq11 3#usize) (f : Final field) : Prop :=
  (∀ y ∈ a.val, Canonical y) ∧ a.val.map fq = [f.1.1, f.1.2, f.2]
/-- The part of t that the party's own two pieces give. -/
def ownT (st : State H) (ρ : Rho) : Program H (Vec 6 Fq) := do
  pure ((← st.tPiece noExt (expandA ρ) (st.me + 1)) + (← st.tPiece noExt (expandA ρ) (st.me + 2)))
def wholeT (st : State H) (ρ : Rho) : Program H (Vec 6 Fq) := do
  let (v, h) ← st.tReceived
  st.takeT noExt (expandA ρ) v h
/-- **The relation** between a Keygen of the crate, with the own seed own, and a state of the model's party. -/
structure Holds (x : nunatak.keygen.Keygen) (st : State H) : Prop where
  job : ∃ roles, x.job = .Generate roles ∧ IsRoles roles st.roles
  place : x.party.val = st.me ∧ x.step.val = st.stage ∧ st.stage ≤ 9 ∧ st.kept = none
  seeds : bytes x.own.val = own ∧ bytes x.nonce.val = str32 st.fresh
  hello : ∀ j : Party, st.stage = 1 ∧ j = st.me ∨ st.stage = 2 →
    ∃ h ∈ st.heard₀ j, h.2.length = 2 - j.val ∧ bytes ((x.heard.val[0]!).val[j.val]!).val = helloBytes H h
  cts : st.stage = 2 → ∃ c ∈ st.heard₁ st.me, c.length = st.me.val ∧ bytes ((x.heard.val[1]!).val[st.me.val]!).val = ctsBytes H c
  secrets : st.stage = 2 → ∀ j < st.me,
    Is H own (st.shared (fun _ => none) j) fun k => bytes (x.keys.val[(third st.me j).val]!).val = str32 k
  unused : bytes (x.keys.val[st.me.val]!).val = List.replicate 32 0
  keys : 3 ≤ st.stage → bytes x.sid.val = str64 st.sid ∧ ∀ p : Party, bytes (x.keys.val[p.val]!).val = str32 (st.keys p)
  held : ∀ r : Role, r ≠ 0 → (if st.role = 2 then 4 else if st.role = 1 ∧ r = 2 then 5 else 3) ≤ st.stage →
    Is H own (st.delta r) fun δ => bytes (x.held.val[(st.roles r).val]!).val = str64 δ
  pieces : ∀ p ≠ st.me, (if st.role = 2 then 4 else if st.role = 1 ∧ p = st.roles 0 then 5 else 3) ≤ st.stage →
    Is H own (st.piece p) (IsPiece (x.pieces.val[p.val]!).val)
  dealer : st.role = 0 → 3 ≤ st.stage → st.stage ≤ 5 →
    Is H own st.dealtOne (Below q x.work.dealt1.val) ∧ Is H own st.dealtTwoAtD (Below q x.work.dealt2.val)
  first : st.role = 1 → 3 ≤ st.stage → st.stage ≤ 5 → Is H own st.dealtOne (Below q x.work.dealt1.val) ∧
    Is H own st.dOneAtE₁ (IsPiece x.work.d1.val) ∧
    ∀ K : Piece, K ≠ 1 → Is H own (st.digits K) (Below 3 (x.work.digits.val[(st.lacker K).val]!).val)
  finals : ∀ p ≠ st.role, (if p = 2 then 5 else 4) ≤ st.stage → Is H own (finalAt st p) (IsFinal x.work.finals.val[p.val]!) ∧
    Is H own (st.myDigests p) fun g => bytes (x.work.chains.val[p.val]!).val = chainBytes g
  earlyRho : st.role ≠ 0 → st.stage = 7 ∨ st.stage = 8 → let other := third st.me (st.roles 0)
    ∃ y, st.got 5 other = some (.rho y) ∧ bytes (x.work.early.val[other.val]!).val = rhoBytes y
  earlyT : st.role ≠ 0 → st.stage = 8 → let e := bytes (x.work.early.val[(st.roles 0).val]!).val
    e.length = openedT (st.roles 0) st.me ∧ ∃ y, st.got 6 (st.roles 0) = some (.rhoT y (readT (st.roles 0 = st.me + 1) e))
  rho : (if st.role = 0 then 7 else 8) ≤ st.stage → Is H own (st.rhoNow noExt) fun ρ => bytes x.rho.val = rhoBytes ρ ∧
    (st.stage ≤ 8 → Is H own (ownT H st ρ) (Below q x.t.val)) ∧
    (st.stage = 9 → Is H own (wholeT H st ρ) fun t => Below q x.t.val t ∧ bytes x.pk.val = (PK.of (ρ, expandA ρ) t).encode ∧
      Below q x.t0.val (modq (low t)))
/-- The share of the crate is the model's share in the last state st, with the pair keys, the salts of the two pieces, and
the seal of the missing piece, on which both holders agreed. -/
structure IsShare (y : nunatak.keygen.Share) (st : State H) (sh : Share) : Prop where
  party : y.party.val = st.me
  keys : ∀ p : Party, bytes (y.keys.val[p.val]!).val = str32 (st.keys p)
  pieces : ∀ p ≠ st.me, IsPair (y.s1.val[p.val]!).val (y.s2.val[p.val]!).val (sh.pieces p) ∧
    bytes (y.salts.val[p.val]!).val = str32 (record H (st.keys p) st.sid).hashSalt
  missing : (y.s1.val[st.me.val]!).val = [] ∧ (y.s2.val[st.me.val]!).val = [] ∧
    bytes (y.salts.val[st.me.val]!).val = List.replicate 32 0
  key : sh.key.1.2 = expandA sh.key.1.1 ∧ bytes y.pk.val = (PK.of sh.key.1 sh.key.2).encode ∧
    Below q y.t0.val (modq (low sh.key.2))
  sealOf : ∃ e s, st.got 8 (st.me + 1) = some (.echo e s) ∧ bytes y.seal.val = str64 s

/-! ## The kinds of abort -/

/-- The test of proof p on the other verifier's final: Malformed if a value is out of range, and Proof if it fails. -/
def disagree (st : State H) (p : Fin 3) (theirs : Bytes) : Option Abort :=
  match readFinal theirs with
  | none => some .Malformed
  | some f => if Is H own (finalAt st p) (Passes · f) then none else some .Proof
/-- The kind of abort when the model's party stops in the state st on the plain bytes parts. early is the dealer's opening
of t, which a signer keeps from round 6. -/
def refusal (st : State H) (early : Bytes) (parts : Party → Bytes) : Abort :=
  let (D, E₁, E₂) := (st.roles 0, st.roles 1, st.roles 2)
  match st.stage with
  | 4 => (if st.role = 0 then disagree H own st 1 ((parts E₂).drop 384)
      else if st.role = 1 then disagree H own st 0 ((parts E₂).drop (8160 + levelsLength 1))
      else disagree H own st 0 (parts E₁) <|> disagree H own st 1 (parts D)).getD .Malformed
  | 5 => (disagree H own st 2 (parts (third st.me E₂))).getD .Malformed
  | 6 | 7 => .Key
  | 8 =>
    let opening (j : Party) := if j = D then early else parts j
    let key := (record H (st.keys (st.me + 1)) st.sid).opening (PState.openIdx st.me 1)
    if opening (st.me + 2) = .ofFn (H.mac (str32 key) (label "open") (opening (st.me + 1))) then .Malformed else .Key
  | 9 => if Is H own (st.rhoNow noExt) fun ρ => Is H own (wholeT H st ρ) fun t => ∀ j ≠ st.me,
      Is H own (st.echoTo ρ t j st.me) (read64 (parts j) = ·) then .Key else .Mac
  | _ => .Malformed
/-- The step of the model's party on an input of bytes. -/
def next (st : State H) (early x : Bytes) : Except Abort (Outbox field (kem H) × State H) := do
  let parts ← opened H own st x
  match run H own (st.step noExt expandA (inbox H own st parts)) with
  | some o => pure o
  | none => throw (refusal H own st early parts)
def early (x : nunatak.keygen.Keygen) (st : State H) : Bytes := bytes (x.work.early.val[(st.roles 0).val]!).val

/-! ## The claims -/

/-- **The calls of key generation**, on all bytes. -/
structure Calls [nunatak.Ext] : Prop where
  new : ∀ party roles mine clock, nunatak.keygen.Keygen.new party roles mine clock ⦃ r =>
    match r with
    | none => ¬ (party.val < 3 ∧ ∃ ρ, IsRoles roles ρ)
    | some x => ∃ (p : Party) (ρ : Roles), party.val = p ∧ IsRoles roles ρ ∧
        Holds H (bytes mine.val) x (.init p ρ (freshOf H (bytes mine.val) clock.val)) ⦄
  advance : ∀ own x st incoming, Holds H own x st → nunatak.keygen.Keygen.advance x incoming ⦃ r =>
    Gives r (if st.stage = 9 then .error .Order else next H own st (early H x st) (bytes incoming.val)) fun y z =>
      Holds H own y.1 z.2 ∧ bytes y.2.val = sealed H z.2 st.stage z.1 ⦄
  finish : ∀ own x st incoming, Holds H own x st → nunatak.keygen.Keygen.finish x incoming ⦃ r =>
    Gives r (if st.stage = 9 then next H own st (early H x st) (bytes incoming.val) else .error .Order) fun y z =>
      ∃ sh ∈ z.2.kept, IsShare H y z.2 sh ⦄
  length : ∀ roles ρ (r i j : Usize), IsRoles roles ρ →
    nunatak.keygen.length (.Generate roles) r i j ⦃ n => n.val = between (messageLength ρ) r.val i.val j.val ⦄
  outbound : ∀ roles ρ (r i : Usize), IsRoles roles ρ → nunatak.keygen.outbound (.Generate roles) r i ⦃ n =>
    n.val = outbound (messageLength ρ) r.val i.val ⦄
  relay : ∀ roles ρ (r : Usize) replies, IsRoles roles ρ → nunatak.keygen.relay (.Generate roles) r replies ⦃ y =>
    Gives y (relayed ρ r.val (replies.val.map fun v => bytes v.val)) fun a b => a.val.map (fun v => bytes v.val) = b ⦄
/-- The key K is the one of which the share is a part. -/
def OfKey (K : Keys) (st : State H) (sh : Share) : Prop := K.a = sh.key.1 ∧ image K.a.2 K.s = sh.key.2 ∧
  ∀ p ≠ st.me, K.piece p = sh.pieces p ∧ K.pair p = str32 (st.keys p)
/-- **Into signing.** from_share makes the party that signing starts from, if ExpandA ends within its bound. -/
def Shares [nunatak.Ext] : Prop := ∀ (O : Oracles) (K : Keys) y st sh (N : Wire.Notes), IsShare H y st sh → OfKey H K st sh →
  N.party st.me = ⟨[], [], [], none, 0, none⟩ → N.names = ⟨[], [], [], []⟩ → nunatak.party.Party.from_share y ⦃ r =>
    (r.isSome ↔ (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (.ofFn K.a.1)).isSome) ∧
    ∀ x ∈ r, Tracks O K st.me x N ⟨[], [], [], []⟩ ∧ x.pk = y.pk ∧ x.seal = y.seal ∧ x.secret.salts = y.salts ∧
      x.preparing = none ∧ x.seen.val = [] ⦄
def vecOf {α : Type} (l : List α) : Result (alloc.vec.Vec α) := if h : l.length ≤ Usize.max then ok (.from l h) else fail .panic
def allOk {α : Type} (l : List (core.result.Result α Abort)) : Option (List α) :=
  l.mapM fun r => match r with | .Ok s => some s | .Err _ => none
/-- Three parties run n more of their rounds up to last by the call step, on the inputs ins, with relay between them, and finish. -/
def togetherBy [nunatak.Ext]
    (step : nunatak.keygen.Keygen → Slice U8 → Result (core.result.Result (nunatak.keygen.Keygen × alloc.vec.Vec U8) Abort))
    (job : nunatak.keygen.Job) (last : ℕ) : ℕ → List nunatak.keygen.Keygen → List (alloc.vec.Vec U8) →
    Result (Option (List nunatak.keygen.Share))
  | 0, xs, ins => do
    let rs ← (xs.zip ins).mapM fun y => nunatak.keygen.Keygen.finish y.1 (alloc.vec.Vec.deref y.2)
    ok (allOk rs)
  | n + 1, xs, ins => do
    let rs ← (xs.zip ins).mapM fun y => step y.1 (alloc.vec.Vec.deref y.2)
    match allOk rs with
    | none => ok none
    | some ys => do
      let replies ← vecOf (ys.map (·.2))
      let r ← nunatak.keygen.relay job ⟨BitVec.ofNat _ (last - n)⟩ (alloc.vec.Vec.deref replies)
      match r with
      | .Ok next => togetherBy step job last n (ys.map (·.1)) next.val
      | .Err _ => ok none
abbrev togetherTo [nunatak.Ext] := togetherBy nunatak.keygen.Keygen.advance
abbrev together [nunatak.Ext] (job : nunatak.keygen.Job) := togetherTo job 8
/-- ML-KEM takes the parties' keys, and decapsulation gives the encapsulated secret. -/
def KemAgrees (own : Party → Bytes) : Prop := ∀ i j : Party, i < j →
  let ek := H.publicKey (.ofFn (coinsOf H (own i) j).1)
  ∃ y ∈ H.encaps ek (H.coins (.ofFn (coinsOf H (own j) i).2) ek), H.decaps (.ofFn (coinsOf H (own i) j).1) y.1 = y.2
/-- **An honest run ends.** If ML-KEM takes their keys and decapsulation gives the encapsulated secret, three parties at their start finish with shares of one
key, whose coefficients lie in [-4, 4]
and whose three pieces sum to it. Each keeps the seal of the piece that it lacks. -/
def Completes [nunatak.Ext] : Prop := ∀ (own : Party → Bytes) (x : Party → nunatak.keygen.Keygen) roles ρ
  (fresh : Party → Str32), IsRoles roles ρ → (∀ p, Holds H (own p) (x p) (.init p ρ (fresh p))) → KemAgrees H own →
  together (.Generate roles) 9 (.ofFn x) (List.replicate 3 (alloc.vec.Vec.new U8)) ⦃ r => ∃ (y : Party → nunatak.keygen.Share)
    (K : Keys) (sid : Str64), r = some (.ofFn y) ∧ size K.s.1 ≤ 4 ∧ size K.s.2 ≤ 4 ∧ ∑ p, K.piece p = (modq K.s.1, modq K.s.2) ∧
      ∀ p, (∃ st sh, st.me = p ∧ st.sid = sid ∧ IsShare H (y p) st sh ∧ OfKey H K st sh) ∧ bytes (y p).seal.val =
        H.digest (str32 (record H (read32 (K.pair p)) sid).hashSalt) (hashBytes (.pieceHash (K.piece p))) ⦄
/-- **Honest messages read back.** Each message of a step has the length that the receiver expects, and its bytes read as
that message. From round 2 on a party sends exactly where a length is due. -/
def Reads : Prop := ∀ own (st : State H) box o, run H own (st.step noExt expandA box) = some o → st.stage ≤ 8 → ∀ j ≠ st.me,
  (2 ≤ st.stage → ((o.1 j).isSome ↔ 0 < bodyLength st.roles st.stage st.me j)) ∧ ∀ m ∈ o.1 j,
    (msgBytes H m).length = bodyLength st.roles st.stage st.me j ∧ match m with
    | .hello h => st.stage = 0 ∧ (read32 (helloBytes H h), blocksAt (helloBytes H h) 32 (2 - st.me.val)) = h
    | .cts c => st.stage = 1 ∧ blocksAt (ctsBytes H c) 0 st.me.val = c
    | .body _ b => 2 ≤ st.stage ∧ readBody st.roles st.stage st.me j (bodyBytes b) = some b
/-- **Key generation refines the model.** -/
def Generates : Prop := Words64 → ∀ [nunatak.Ext] (H : Hashes), Runs H → FqLaws ∧ Calls H ∧ Shares H ∧ Completes H ∧ Reads H

end Refine.Nunatak.Keygen
