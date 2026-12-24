import Refine.Nunatak.Statement.EngineValues
import Refine.Nunatak.Statement.Party
import Rust.Nunatak.Funs
/-!
# No call of a party fails to return

A party of the crate lives through a sequence of calls: it is made from its key, runs batches with the other parties, and
signs. This file says that from every state that such a sequence reaches, every public call of src/party.rs returns, with
no panic, overflow, index out of range or endless loop, on all incoming bytes, and that the relation of Statement/Party holds
there, so that its claims on the calls of signing apply. It also says what each call of a batch gives: its message or its kind
of abort, and the party's whole new state. Where a call hands bytes to the engine, the claim names the engine's call and
passes on its result. What the engine's values mean against the model is the subject of other files.

The outside calls return, with values of the lengths, ranges and forms that Defined names, and agree from call to call as Calling says. For the crate's own
hashes this rests on their streams: each must hold the values that a rejection loop keeps. The claims are for 64-bit words, a
party that has taken part in fewer than 2^20 batches, incoming messages under 2^30 bytes and messages to sign under 2^29. That
count of batches takes in failed ones and never falls, and the crate does not stop at it. The
calls that make a party also take keys that are not keys of the model, such as a t₀ that is not the low part of t, and nothing is
said of the parties that these give. Allocation is not modelled.
-/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak Classical Wire
open nunatak (Abort)
open Refine.Nunatak.Engine (PointAt CoinWords IsPlan planBytes requestBytes b32Bytes)

/-- The call returns. -/
def Returns {α : Type} (r : Result α) : Prop := ∃ a, r = ok a

/-! ## The outside calls -/

/-- From each place on, the stream holds a draw of 32 bytes that is no node. -/
def Points (f : ℕ → Fin 256) : Prop := ∀ i, ∃ a, PointAt f i a
/-- The labels of the streams from which points are drawn. -/
def Coined (l : Bytes) : Prop := ∃ i, l = Engine.labelOf "coins" i
/-- Each call into src/hash.rs that a party makes returns: a stream at its start, with draws that are no nodes, the first
such draw, the first weights of one sequence for each seed or first digest, the first weight of a first digest as the head of its chain, a point that is no
node, and the expansions with values of their
lengths and ranges. -/
structure Defined [nunatak.Ext] : Prop where
  stream : ∀ k s l n, nunatak.hash.stream k s l n ⦃ r => ∃ f, Mldsa.Gives r f 0 ∧ (Coined (bytes l.val) → Points f) ⦄
  coinWords : CoinWords
  weights : ∀ s, ∃ w : ℕ → Std.Array U64 4#usize, ∀ n : Usize, n.val ≤ 2 ^ 24 →
    nunatak.hash.weight_words s n ⦃ r => r.val = (List.range n.val).map w ⦄
  oracle : ∀ s g, ∃ w : ℕ → Std.Array U64 4#usize,
    (∀ n : Usize, n.val ≤ 2 ^ 24 → nunatak.hash.oracle_words s g n ⦃ r => r.val = (List.range n.val).map w ⦄) ∧
    nunatak.hash.coin_head s g.to_slice ⦃ r => fieldAt (bytes r.val) 0 = gf (w 0) ⦄
  point : ∀ s x, nunatak.hash.point_words s x ⦃ r => 2 ^ 16 ≤ Nat.ofDigits (2 ^ 64) (nats r.val) ⦄
  digest : ∀ k x, Returns (nunatak.hash.digest k x)
  mac : ∀ k l d, Returns (nunatak.hash.mac k l d)
  sid : ∀ x, Returns (nunatak.hash.sid x)
  padName : ∀ s x, Returns (nunatak.hash.pad_name s x)
  hedge : ∀ seed clock k, Returns (nunatak.hash.hedge seed clock k)
  nonce : ∀ k s n, nunatak.hash.nonce_piece k s n ⦃ r =>
    r.1.val.length = 1280 ∧ r.2.val.length = 1280 ∧ (∀ x ∈ r.1.val, x.val < q) ∧ ∀ x ∈ r.2.val, x.val < 8 ⦄
  attempt : ∀ k s n, nunatak.hash.attempt_piece k s n ⦃ r => r.1.val.length = 1280 ∧ r.2.1.val.length = 1536 ∧
    r.2.2.val.length = 1536 ∧ (∀ x ∈ r.1.val, -171 ≤ x.val ∧ x.val ≤ 170) ∧ (∀ x ∈ r.2.1.val, -9 ≤ x.val ∧ x.val ≤ 8) ∧
    ∀ x ∈ r.2.2.val, x.val < 16 ⦄
  eta : ∀ k s n, nunatak.hash.eta k s n ⦃ r => r.val.length = 1536 ∧ ∀ x ∈ r.val, x.val < 16 ⦄
  etaKey : ∀ k s n, Returns (nunatak.hash.eta_key k s n)
  masks : ∀ k s n, nunatak.hash.tag_masks k s n ⦃ r => (∀ x ∈ r.1.val, x.val < q) ∧ ∀ x ∈ r.2.val, x.val < q ⦄
  chi : ∀ k s, nunatak.hash.chi k s ⦃ r => r.val.length = 25344 ∧ ∀ x ∈ r.val, x.val < q ⦄
  keyMasks : ∀ k s, nunatak.hash.key_masks k s ⦃ r => r.val.length = 256 ∧ ∀ t ∈ r.val, ∀ x ∈ t.val, x.val < q ⦄
  link : ∀ k s, Returns (nunatak.hash.online_mac_key k s)

/-- The plan of a batch in work. -/
def planIn : nunatak.party.Preparing → nunatak.engine.Plan
  | .Begun p _ | .Asked p _ | .Joined p _ _ | .Running p _ => p
/-- The two choices of outside calls expand keys alike. -/
def SameSeeds (X Y : nunatak.Ext) : Prop := Y.hash_stream = X.hash_stream ∧
  Y.hash_nonce_piece = X.hash_nonce_piece ∧ Y.hash_attempt_piece = X.hash_attempt_piece ∧ Y.hash_eta = X.hash_eta ∧
  Y.hash_eta_key = X.hash_eta_key ∧ Y.hash_tag_masks = X.hash_tag_masks ∧ Y.hash_chi = X.hash_chi ∧
  Y.hash_key_masks = X.hash_key_masks ∧ Y.hash_online_mac_key = X.hash_online_mac_key
/-- They have the same hashes for a batch. -/
def SameHashes (X Y : nunatak.Ext) : Prop := Y.hash_sid = X.hash_sid ∧ Y.hash_digest = X.hash_digest ∧
  Y.hash_mac = X.hash_mac ∧ Y.hash_pad_name = X.hash_pad_name ∧ Y.hash_weight_words = X.hash_weight_words ∧
  Y.hash_oracle_words = X.hash_oracle_words ∧ Y.hash_coin_head = X.hash_coin_head ∧ Y.hash_point_words = X.hash_point_words
/-- Outside calls may differ from call to call, as in a game that answers them from tables: the expansions are those of seeds,
and the hashes of a batch depend on its plan alone. -/
structure Calling where (seeds : nunatak.Ext) (batch : nunatak.engine.Plan → nunatak.Ext)
/-- The outside calls X may serve a call of signing, -/
def Calling.Signs (C : Calling) (X : nunatak.Ext) : Prop := @Defined X ∧ SameSeeds C.seeds X
/-- and a call of the batch that the party has in work. -/
def Calling.Allows (C : Calling) (x : nunatak.party.Party) (X : nunatak.Ext) : Prop :=
  C.Signs X ∧ ∀ y ∈ x.preparing, SameHashes (C.batch (planIn y)) X

/-! ## The states that calls reach -/

/-- A key that a party is made from, as Statement/Party's Begins takes it: some key K of the model, of which the party holds the
two pieces and pair keys that it does not lack, the encoded public key and t₀, with the matrix of ExpandA. -/
def KeyOk (number : Usize) (pair : Std.Array (Std.Array U8 32#usize) 3#usize) (s1 s2 : Std.Array (alloc.vec.Vec U32) 3#usize)
    (pk : alloc.vec.Vec U8) (t0 : alloc.vec.Vec U32) : Prop := ∃ (K : Keys) (p : Protocol.Party), number.val = p ∧
  (∀ J : Protocol.Party, J ≠ p → IsPair (s1.val[J.val]!).val (s2.val[J.val]!).val (K.piece J) ∧
    bytes (pair.val[J.val]!).val = K.pair J) ∧
  bytes pk.val = (PK.of K.a (image K.a.2 K.s)).encode ∧ Below q t0.val (modq (low (image K.a.2 K.s))) ∧
  K.a.2 = Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn K.a.1))
/-- Short inputs. -/
def Short (x : Slice U8) : Prop := x.val.length < 2 ^ 30
/-- The party has taken part in fewer than 2^20 batches. -/
def Room (x : nunatak.party.Party) : Prop := x.seen.val.length < 2 ^ 20
/-- The states of a party after any calls, each under outside calls that C allows. -/
inductive Reached (C : Calling) : nunatak.party.Party → Prop
  | new {number pair s1 s2 pk t0 x} : KeyOk number pair s1 s2 pk t0 →
      nunatak.party.Party.new number pair s1 s2 pk t0 = ok (some x) → Reached C x
  | share {share : nunatak.keygen.Share} {x} : KeyOk share.party share.keys share.s1 share.s2 share.pk share.t0 →
      nunatak.party.Party.from_share share = ok (some x) → Reached C x
  | abandon {x x'} : Reached C x → nunatak.party.Party.abandon x = ok x' → Reached C x'
  | discard {x roles x'} : Reached C x → nunatak.party.Party.discard x roles = ok x' → Reached C x'
  | begin [X : nunatak.Ext] {x plan seed clock r x'} :
      C.Signs X → Reached C x →
      nunatak.party.Party.begin x plan seed clock = ok (r, x') → Reached C x'
  | ask [X : nunatak.Ext] {x} {n2 : Slice U8} {r x'} :
      C.Signs X → Reached C x → nunatak.party.Party.ask x n2 = ok (r, x') → Reached C x'
  | dealt [X : nunatak.Ext] {x} {reply : Slice U8} {r x'} :
      C.Allows x X → Reached C x → Room x → Short reply → nunatak.party.Party.dealt x reply = ok (r, x') →
      Reached C x'
  | join [X : nunatak.Ext] {x roles} {msg : Slice U8} {seed clock r x'} :
      C.Signs X → Reached C x → Short msg →
      nunatak.party.Party.join x roles msg seed clock = ok (r, x') → Reached C x'
  | exchange [X : nunatak.Ext] {x} {msg : Slice U8} {r x'} :
      C.Allows x X → Reached C x → Room x → Short msg → nunatak.party.Party.exchange x msg = ok (r, x') →
      Reached C x'
  | sign [X : nunatak.Ext] {x roles} {ctx msg : Slice U8} {width r x'} :
      C.Signs X → Reached C x → msg.val.length < 2 ^ 29 →
      nunatak.party.Party.sign x roles ctx msg width = ok (r, x') → Reached C x'
  | signing [X : nunatak.Ext] {x} {reply : Slice U8} {r x'} :
      C.Signs X → Reached C x → Short reply →
      nunatak.party.Party.impl.signing x reply = ok (r, x') → Reached C x'
  | cosign [X : nunatak.Ext] {x approval} {incoming : Slice U8} {r x' a'} :
      C.Signs X → Reached C x → Short incoming →
      approval.formatted.val.length < 2 ^ 30 → nunatak.party.Party.cosign x approval incoming = ok (r, x', a') →
      Reached C x'

/-! ## What the calls of a batch do -/

/-- The plans that a party takes. -/
def PlanOk (r : nunatak.engine.Plan) : Prop := ∃ p, IsPlan r p ∧ p.Ok
/-- The bytes x are the message of round 0, the plan and E₁'s fresh bytes. -/
def IsBegin (r : nunatak.engine.Plan) (n1 x : Bytes) : Prop := ∃ p, IsPlan r p ∧ p.Ok ∧ x = planBytes p ++ n1
/-- The bytes x are the request of the plan and both signers' fresh bytes, under the key's hash tr. -/
def IsRequest (tr : Bytes) (r : nunatak.engine.Plan) (n1 n2 x : Bytes) : Prop := ∃ rq : Nunatak.Engine.Request,
  IsPlan r rq.plan ∧ rq.plan.Ok ∧ n1 = b32Bytes rq.n₁ ∧ n2 = b32Bytes rq.n₂ ∧ x = requestBytes tr rq

section Batch
variable [nunatak.Ext] (x : nunatak.party.Party)
/-- The marks and the count of attempts that signing reads, as a note with no session or batch in work. -/
def noteIn : Note := ⟨(marks x).1, (marks x).2.1, (marks x).2.2, none, x.made.val, none⟩
/-- The keys that the party hands to the engine. -/
def keysIn : nunatak.engine.Keys := ⟨x.number, x.secret.pair, x.secret.s1, x.secret.s2, x.public.a, x.public.tr⟩
/-- The roundings of the plan's old nonces, if the party holds each unspent and idle under the plan's roles. -/
def olds (plan : nunatak.engine.Plan) : Except Abort (List (alloc.vec.Vec U8)) :=
  ((plan.old.val.map oldName).mapM (findNonce (noteIn x) plan.roles)).map (·.filterMap fun k => (x.nonces.val[k]?).map (·.rounding))
/-- The party with no batch in work. -/
def idle : nunatak.party.Party := { x with preparing := none }
/-- The batch of the plan ends and drops its old nonces, and all else stays. -/
def Drops (plan : nunatak.engine.Plan) (x' : nunatak.party.Party) : Prop :=
  x'.nonces.val = x.nonces.val.map (fun m => if m.name ∈ plan.old.val ∧ m.roles = plan.roles then
    { m with spent := true, busy := false } else m) ∧ { x' with nonces := x.nonces } = idle x
/-- A call out of turn ends the batch in work, which drops its old nonces after a body, or at E₁ with no answer to round 0. -/
def Quits (x' : nunatak.party.Party) : Prop := match x.preparing with
  | some (.Begun plan _) | some (.Running plan _) => Drops x plan x'
  | _ => x' = idle x
/-- A batch is in work. E₂'s answer to round 0 does not count, since no MAC has shown that E₁ asked for it. -/
def InWork : Prop := match x.preparing with | none | some (.Joined ..) => False | _ => True
/-- The party notes the name of a batch. -/
def Sees (sid : Std.Array U8 64#usize) (x' : nunatak.party.Party) : Prop :=
  x'.seen.val = x.seen.val ++ [sid] ∧ { x' with seen := x.seen } = x
/-- Round 0 at E₁. -/
def Opening (plan : nunatak.engine.Plan) (seed : Std.Array U8 32#usize) (clock : U64)
    (r : core.result.Result (alloc.vec.Vec U8) Abort) (x' : nunatak.party.Party) : Prop :=
  if InWork x then r = .Err .Order ∧ x' = x
  else if ¬ PlanOk plan then r = .Err .Malformed ∧ x' = x
  else if plan.roles.first ≠ x.number then r = .Err .Order ∧ x' = x
  else match olds x plan with
    | .error e => r = .Err e ∧ x' = x
    | .ok _ => ∃ n1 m, nunatak.hash.hedge seed clock x.secret.pair.val[plan.roles.second.val]! = ok n1 ∧ r = .Ok m ∧
        IsBegin plan (bytes n1.val) (bytes m.val) ∧ x' = { x with preparing := some (.Begun plan n1) }
/-- Round 0 at E₂, which answers with its fresh bytes and its tag on the request. -/
def Joining (roles : nunatak.Roles) (msg : Slice U8) (seed : Std.Array U8 32#usize) (clock : U64)
    (r : core.result.Result (alloc.vec.Vec U8) Abort) (x' : nunatak.party.Party) : Prop :=
  if InWork x then r = .Err .Order ∧ x' = x
  else if h : ∃ y : nunatak.engine.Plan × Std.Array U8 32#usize, IsBegin y.1 (bytes y.2.val) (bytes msg.val) then
    let plan := h.choose.1
    let key := x.secret.pair.val[plan.roles.first.val]!
    if plan.roles ≠ roles ∨ plan.roles.second ≠ x.number then r = .Err .Order ∧ x' = x
    else match olds x plan with
      | .error e => r = .Err e ∧ x' = x
      | .ok _ => ∃ n2 sid tag m, ∃ rq : Slice U8, nunatak.hash.hedge seed clock key = ok n2 ∧
          IsRequest (bytes x.public.tr.val) plan (bytes h.choose.2.val) (bytes n2.val) (bytes rq.val) ∧
          nunatak.hash.sid rq = ok sid ∧ nunatak.engine.request_tag key sid false = ok tag ∧ r = .Ok m ∧
          m.val = n2.val ++ tag.val ∧ x' = { x with preparing := some (.Joined plan h.choose.2 n2) }
  else r = .Err .Malformed ∧ x' = x
/-- E₁ sends the dealer the request, its own tag on it and E₂'s. -/
def Asking (answer : Slice U8) (r : core.result.Result (alloc.vec.Vec U8) Abort) (x' : nunatak.party.Party) : Prop :=
  match x.preparing with
  | some (.Begun plan n1) => if answer.val.length ≠ 64 then r = .Err .Malformed ∧ Drops x plan x' else
      ∃ (rq m : alloc.vec.Vec U8) (sid : _) (tag : _),
        IsRequest (bytes x.public.tr.val) plan (bytes n1.val) (bytes (answer.val.take 32)) (bytes rq.val) ∧
        nunatak.hash.sid rq.deref = ok sid ∧
        nunatak.engine.request_tag x.secret.pair.val[plan.roles.second.val]! sid true = ok tag ∧ r = .Ok m ∧
        m.val = rq.val ++ tag.val ++ answer.val.drop 32 ∧ x' = { x with preparing := some (.Asked plan rq) }
  | _ => r = .Err .Order ∧ Quits x x'
/-- The dealer takes a request under the roles that its caller names, followed by two tags, and frames the engine's two parts. -/
def Dealing (roles : nunatak.Roles) (rq : Slice U8) (r : core.result.Result (alloc.vec.Vec U8) Abort) : Prop :=
  if h : 64 ≤ rq.val.length ∧ ∃ plan, ∃ n1 n2,
      IsRequest (bytes x.public.tr.val) plan n1 n2 (bytes (rq.val.take (rq.val.length - 64))) then
    if h.2.choose.roles ≠ roles then r = .Err .Order else
    ∃ o, nunatak.engine.dealer (keysIn x) rq = ok o ∧ match o with
      | .Err e => r = .Err e
      | .Ok (one, two) => ∃ m, r = .Ok m ∧ bytes m.val = le 4 one.val.length ++ bytes one.val ++ bytes two.val
  else r = .Err .Malformed
/-- E₁ takes the dealer's reply, once for each name. -/
def Taking (reply : Slice U8) (r : core.result.Result (alloc.vec.Vec U8) Abort) (x' : nunatak.party.Party) : Prop :=
  match x.preparing with
  | some (.Asked plan rq) => ∃ sid, nunatak.hash.sid rq.deref = ok sid ∧
      let n := number ((bytes reply.val).take 4)
      if sid ∈ x.seen.val then r = .Err .Used ∧ x' = idle x
      else if reply.val.length < 4 + n then r = .Err .Malformed ∧ x' = idle x
      else match olds x plan with
      | .error e => r = .Err e ∧ x' = idle x
      | .ok old => ∃ (v : alloc.vec.Vec _) (one two : Slice U8) (o : _), v.val = old ∧ one.val = (reply.val.drop 4).take n ∧
          two.val = reply.val.drop (4 + n) ∧ nunatak.engine.open_first (keysIn x) rq.deref v one two = ok o ∧ match o with
          | .Err e => r = .Err e ∧ x' = idle x
          | .Ok (s, m) => r = .Ok m ∧ ∃ x₁, Sees x sid x₁ ∧ x' = { x₁ with preparing := some (.Running plan s) }
  | _ => r = .Err .Order ∧ Quits x x'
/-- The bytes are 256 key tags U and, for each attempt, its tags on η, ξ and ξ'. -/
def Tagged (y : nunatak.engine.Prepared) (U : Fin 256 → Protocol.Tag) (τs : List (Protocol.Tag × Protocol.Tag × GF)) : Prop :=
  τs.length = y.plan.attempts.val.length ∧ bytes y.tags.val = (List.ofFn fun k => tagBytes (U k)).flatten ++
    τs.flatMap fun τ => fieldBytes τ.2.2 ++ tagBytes τ.1 ++ tagBytes τ.2.1
def WellTagged (y : nunatak.engine.Prepared) : Prop := ∃ U τs, Tagged y U τs
/-- A prepared batch has a valid plan, a rounding of 1280 values below 8 for each fresh nonce, a masked w₁ of 1536 values below
16 for each attempt, and its tags. -/
def Keepable (y : nunatak.engine.Prepared) : Prop := PlanOk y.plan ∧
  y.rounding.val.length = y.plan.fresh.val ∧ (∀ g ∈ y.rounding.val, ∃ G : Vec 5 (ZMod 8), Below 8 g.val G) ∧
  y.masked.val.length = y.plan.attempts.val.length ∧ (∀ w ∈ y.masked.val, ∃ W : Vec 6 (ZMod 16), Below 16 w.val W) ∧ WellTagged y
/-- The party keeps the batch y: its marks grow as Statement/Wire's keep says, with y's roundings, masked values and tags. -/
def Stores (y : nunatak.engine.Prepared) (x' : nunatak.party.Party) : Prop := ∃ U τs, Tagged y U τs ∧
  keep (bytes y.sid.val) y.plan (noteIn x) = .ok (noteIn x') ∧
  x'.nonces.val.map (·.rounding) = x.nonces.val.map (·.rounding) ++ y.rounding.val ∧
  (∃ tags : alloc.vec.Vec RustTag, IsTags tags.val U ∧ x'.batches.val = x.batches.val ++ [⟨y.sid, y.plan.roles, tags⟩]) ∧
  (∃ l, x'.attempts.val = x.attempts.val ++ l ∧ l.map (·.masked) = y.masked.val ∧ List.Forall₂ (fun m τ =>
    IsTag m.tags.nonce τ.1 ∧ IsTag m.tags.commit τ.2.1 ∧ fieldAt (bytes m.tags.eta.val) 0 = τ.2.2) l τs) ∧
  { x' with batches := x.batches, nonces := x.nonces, attempts := x.attempts } = idle x
/-- After the engine's step gave the signer s and the reply m: the batch goes on, or it has finished and is kept under the last
name that the party has seen, which no earlier batch or nonce has. If an old nonce is no longer free, the batch ends as Ends
says. -/
def Goes (plan : nunatak.engine.Plan) (s : nunatak.engine.Signer) (m : Option (alloc.vec.Vec U8))
    (Ends : nunatak.party.Party → Prop) (r : core.result.Result (Option (alloc.vec.Vec U8)) Abort)
    (x' : nunatak.party.Party) : Prop :=
  if nunatak.engine.Signer.finished s = ok true then
    ∃ y, nunatak.engine.Signer.prepared s = ok (.Ok y) ∧ Keepable y ∧ y.plan = plan ∧
      x.seen.val.getLast? = some y.sid ∧ x.seen.val.Nodup ∧ y.sid ∉ x.batches.val.map (·.sid) ∧
      (∀ k ∈ x.nonces.val, k.name.sid ≠ y.sid) ∧ match olds x plan with
      | .ok _ => r = .Ok m ∧ Stores x y x'
      | .error e => r = .Err e ∧ Ends x'
  else r = .Ok m ∧ x' = { x with preparing := some (.Running plan s) }
/-- The party forgets what no call can use again, if it has no session or batch in work. -/
def Forgets (x' : nunatak.party.Party) : Prop := nunatak.party.Party.forget x = ok x' ∧
  x'.seen = x.seen ∧ x'.preparing = x.preparing ∧ if x.signing = none ∧ ¬ InWork x then noteIn x' = (noteIn x).forget else x' = x
/-- A signer takes a message of the other signer and then forgets. E₂ takes the first
message once for each name, and drops nothing if it refuses it. -/
def Exchanging (msg : Slice U8) (r : core.result.Result (Option (alloc.vec.Vec U8)) Abort) (x' : nunatak.party.Party) : Prop :=
  match x.preparing with
  | some (.Joined plan n1 n2) => ∃ (x₂ : _) (rq : Slice U8) (sid : _), Forgets x₂ x' ∧
      IsRequest (bytes x.public.tr.val) plan (bytes n1.val) (bytes n2.val) (bytes rq.val) ∧ nunatak.hash.sid rq = ok sid ∧
      if sid ∈ x.seen.val then r = .Err .Used ∧ x₂ = idle x else match olds x plan with
      | .error e => r = .Err e ∧ x₂ = idle x
      | .ok old => ∃ (v : alloc.vec.Vec _) (o : _), v.val = old ∧
          nunatak.engine.open_second (keysIn x) plan n1 n2 v msg = ok o ∧ match o with
          | .Err e => r = .Err e ∧ x₂ = idle x
          | .Ok (s, m) => ∃ x₁, Sees x sid x₁ ∧ Goes x₁ plan s (some m) (· = idle x₁) r x₂
  | some (.Running plan s) => ∃ x₂ o s', Forgets x₂ x' ∧
      nunatak.engine.Signer.exchange s msg = ok (o, s') ∧ match o with
      | .Err e => r = .Err e ∧ Drops x plan x₂
      | .Ok m => Goes x plan s' m (Drops x plan) r x₂
  | _ => r = .Err .Order ∧ Quits x x'
end Batch

/-! ## The claims -/

/-- The names of the first k nonces that are under these roles, unspent and idle, and on which no unused attempt stands. -/
def spares (x : nunatak.party.Party) (roles : nunatak.Roles) (k : ℕ) : List nunatak.engine.OldNonce :=
  (List.range k).filterMap fun j =>
  (x.nonces.val[j]?).bind fun m => if m.roles = roles ∧ m.spent = false ∧ m.busy = false ∧
    ¬ ∃ a ∈ x.attempts.val, a.nonce.val = j ∧ a.used = false then some m.name else none
/-- **Every call returns**, and a call of a batch gives what is written above. The two calls that run a signer of the engine
ask that the hashes are those of its batch (Now). -/
structure Total [nunatak.Ext] (Now : Prop) (x : nunatak.party.Party) : Prop where
  tracks : ∃ O K p N st, Runs O ∧ Tracks O K p x N st
  running : x.seen.val.Nodup ∧ ∀ plan s, x.preparing = some (.Running plan s) → x.seen.val.getLast? = some s.sid
  reads : nunatak.party.Party.public_key x = ok x.pk.deref ∧ nunatak.party.Party.impl.seal x = ok x.seal ∧
    nunatak.party.Party.attempts_made x = ok x.made ∧ ∀ a, nunatak.party.Approval.impl.released a = ok a.released
  abandon : Returns (nunatak.party.Party.abandon x)
  discard : ∀ roles, Returns (nunatak.party.Party.discard x roles)
  ready : ∀ roles, nunatak.party.Party.ready x roles ⦃ r => r.val = (List.range x.attempts.val.length).countP fun t =>
    (noteIn x).attempts[t]!.used = false ∧ (noteIn x).spent t = false ∧ (noteIn x).roles t = some roles ⦄
  /-- The count is not claimed. -/
  store : Returns (nunatak.party.Party.store x)
  plan : ∀ roles count, nunatak.party.Party.plan x roles count ⦃ r => let n := if count.val ≤ 64 then count.val else 0
    r.roles = roles ∧ r.old.val = (spares x roles x.nonces.val.length).take n ∧ r.fresh.val = n - r.old.val.length ∧
    nats r.attempts.val = List.range n ∧
    (Valid roles → 1 ≤ count.val → count.val ≤ 64 → PlanOk r ∧ ∃ l, olds x r = .ok l) ⦄
  awaits : nunatak.party.Party.awaits_reply x ⦃ r => match x.preparing with
    | some (.Running _ s) => nunatak.engine.Signer.finished s = ok !r
    | y => r = y.isSome ⦄
  begin : ∀ plan seed clock, nunatak.party.Party.begin x plan seed clock ⦃ r x' => Opening x plan seed clock r x' ⦄
  join : ∀ roles msg seed clock, Short msg →
    nunatak.party.Party.join x roles msg seed clock ⦃ r x' => Joining x roles msg seed clock r x' ⦄
  ask : ∀ answer, nunatak.party.Party.ask x answer ⦃ r x' => Asking x answer r x' ⦄
  deal : ∀ roles rq, Short rq → nunatak.party.Party.deal x roles rq ⦃ r => Dealing x roles rq r ⦄
  dealt : Now → ∀ reply, Short reply → nunatak.party.Party.dealt x reply ⦃ r x' => Taking x reply r x' ⦄
  exchange : Now → ∀ msg, Short msg → nunatak.party.Party.exchange x msg ⦃ r x' => Exchanging x msg r x' ⦄
  approve : ∀ roles (ctx msg : Slice U8), msg.val.length < 2 ^ 29 → Returns (nunatak.party.Party.approve x roles ctx msg)
  sign : ∀ roles (ctx msg : Slice U8) width, msg.val.length < 2 ^ 29 → Returns (nunatak.party.Party.sign x roles ctx msg width)
  signing : ∀ reply, Short reply → Returns (nunatak.party.Party.impl.signing x reply)
  cosign : ∀ approval incoming, Short incoming → approval.formatted.val.length < 2 ^ 30 →
    Returns (nunatak.party.Party.cosign x approval incoming)
/-- **The claim.** The calls that make a party return on all inputs, and every call returns from each state that calls
reach. -/
def Totals : Prop := Words64 →
  (∀ number pair s1 s2 pk t0, Returns (nunatak.party.Party.new number pair s1 s2 pk t0)) ∧
  (∀ share, Returns (nunatak.party.Party.from_share share)) ∧
  ∀ C x, Reached C x → Room x → ∀ X, C.Signs X → @Total X (C.Allows x X) x

end Refine.Nunatak
