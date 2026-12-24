import Meta.Num
import Sylvanite.Spec.Code.ProtoMain
import Sylvanite.Spec.Code.Erase
import Sylvanite.Gen.Api
/-!
What the functions of code/core/src/api.rs do, in terms of the protocol's entry points (keygen.rs, client.rs,
server.rs): the lengths, the shape of a suite, the client's and the server's sides, evaluation-only keys, and what
does not depend on the suite. An equation between two calls also says that they panic together.
-/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Api

abbrev Str := Slice U8
abbrev Buf := alloc.vec.Vec U8
abbrev DigestArr := Array U8 num(digestBytes)#usize
abbrev Ref := Array U8 num(digestBytes + 1)#usize
abbrev Words := Array U64 num(digestWords)#usize
/-- A call of an entry point, and a call of the API. -/
abbrev Core (α : Type) := Result (core.result.Result α params_ctx.Error)
abbrev Out (α : Type) := Result (core.result.Result α error.ApiError)

/-- The error of the same name. -/
def err : params_ctx.Error → error.ApiError
  | .Deserialize => .Deserialize | .InvalidKey => .InvalidKey | .InvalidInput => .InvalidInput
  | .InvalidRequest => .InvalidRequest | .Verify => .Verify | .Blind => .Blind | .KeyGen => .KeyGen

/-- Runs `x`, passes on its error, and continues with `f` on success. -/
def via {α β : Type} (x : Core α) (f : α → Out β) : Out β := Std.bind x fun
  | .Ok a => f a
  | .Err e => .ok (.Err (err e))

def good {α : Type} (a : α) : Out α := .ok (.Ok a)
def bad {α : Type} (e : error.ApiError) : Out α := .ok (.Err e)

/-- The bytes of a digest: its words, least significant byte first. -/
def digestBytes (d : Words) : List Byte := Hash.bytes (List.ofFn (digestV d))

/-- `b` and `d` are the same bytes. See `Common.same`. -/
def Same (b : DigestArr) (d : Words) : Prop := bytesV b.val = digestBytes d

/-- `r` is the reference `id || kid`. -/
def IsRef (r : Ref) (id : U8) (kid : Words) : Prop := bytesV r.val = id.bv :: digestBytes kid

open Classical in
/-- Accepts `key` if `r` names it. -/
noncomputable def named (cx : params_ctx.Ctx) (r : Ref) (key : keygen.Key) : Out api.PublicKey :=
  if IsRef r cx.s.id key.kid then good ⟨cx, key⟩ else bad .InvalidKey

/-- The server that `load` builds: two equal copies of the decryption key, the check on. -/
def serverOf (cx : params_ctx.Ctx) (sk : Str) (key : server.ServerKey) : api.Server :=
  ⟨cx, key, key.st, ⟨sk⟩, true⟩

/-- `srv` came from `load`, with the fault check left on or turned off. -/
def IsServer (cx : params_ctx.Ctx) (srv : api.Server) : Prop :=
  ∃ sk key check, server.load_sk cx sk = .ok (.Ok key) ∧ srv = { serverOf cx sk key with check }

/-- The check is on and the two copies of the decryption key differ. -/
def Damaged (srv : api.Server) : Prop := srv.check = true ∧ srv.key.st ≠ srv.second

/-- The session, evaluation key and server with their secrets overwritten by zeros. The session is also marked as used;
all else is unchanged. -/
def erased (s : api.Session) : api.Session :=
  { s with
    used := true
    st := { s.st with
      inputs := each (each fun _ => 0#u8) s.st.inputs
      src := each (fun _ => 0#u32) s.st.src
      blind := each (fun _ => zeroF) s.st.blind } }

def erasedEk (ek : server.EvalKey) : server.EvalKey := { ek with k := each (fun _ => zeroF) ek.k }

def erasedServer (s : api.Server) : api.Server :=
  { s with
    key := { s.key with st := each (fun _ => 0#u64) s.key.st, ek := erasedEk s.key.ek }
    second := each (fun _ => 0#u64) s.second
    sk := each (fun _ => 0#u8) s.sk }

/-- Lengths in bytes. The maxima allow l log2 D siblings per proof (SPEC 10, Sizes). -/
structure Sizes where
  (minPk maxPk short ek minReq maxReq resp : ℕ)

/-- The length functions return `n`. The keys, requests and responses that the listed entry points accept have such
lengths, and so has the response that `blind_evaluate` returns. So the API's length checks in front of them refuse
nothing more, and the bounds are safe for reading from a network. `shorten` is not listed: see `Client.shorten`. -/
structure Lengths (cx : params_ctx.Ctx) (n : Sizes) : Prop where
  minPk : sizes.min_public_key cx.s ⦃ r => r.val = n.minPk ⦄
  maxPk : sizes.max_public_key cx.s ⦃ r => r.val = n.maxPk ⦄
  short : sizes.short_key cx.s ⦃ r => r.val = n.short ⦄
  ek : sizes.evaluation_key cx.s ⦃ r => r.val = n.ek ⦄
  minReq : sizes.min_request cx.s ⦃ r => r.val = n.minReq ⦄
  maxReq : sizes.max_request cx.s ⦃ r => r.val = n.maxReq ⦄
  resp : sizes.response cx.s ⦃ r => r.val = n.resp ⦄
  validate : ∀ b key, keygen.validate cx b = .ok (.Ok key) → n.minPk ≤ b.length ∧ b.length ≤ n.maxPk
  loadShort : ∀ b key, keygen.load_short cx b = .ok (.Ok key) → b.length = n.short
  loadSk : ∀ b key, server.load_sk cx b = .ok (.Ok key) → b.length = num(3 * digestBytes + 3)
  loadEk : ∀ b ek, server.load_ek cx b = .ok (.Ok ek) → b.length = n.ek
  request : ∀ sk key info req r, server.load_sk cx sk = .ok (.Ok key) →
    server.blind_evaluate cx key info req = .ok (.Ok r) →
    n.minReq ≤ req.length ∧ req.length ≤ n.maxReq ∧ r.length = n.resp
  response : ∀ st b o, client.finalize cx st b = .ok (.Ok o) → b.length = n.resp

/-- What the constants of the trait `Suite` (code/sylvanite/src/suite.rs) claim, and the lengths of
what the parties produce. -/
structure Shape (cx : params_ctx.Ctx) (n : Sizes) : Prop where
  /-- `ID` selects this suite. -/
  suite : suites.suite cx.s.id = .ok (some cx.s)
  generate : ∀ d pk sk, keygen.generate cx d = .ok (.Ok (pk, sk)) →
    n.minPk ≤ pk.length ∧ pk.length ≤ n.maxPk ∧ sk.length = num(3 * digestBytes + 3)
  skBytes : params.SK_BYTES.val = num(3 * digestBytes + 3)
  shorten : ∀ b o, keygen.shorten cx b = .ok (.Ok o) → o.length = n.short
  putEk : ∀ ek b, LoadedEk cx ek → server.put_ek cx ek = .ok b → b.length = n.ek
  /-- Under every key that loads; `OUTPUTS` is `n_main`. -/
  blind : ∀ key info xs rnd req st, Loaded cx key → client.blind cx key info xs rnd = .ok (.Ok (req, st)) →
    xs.length = cx.s.n_main.val ∧ n.minReq ≤ req.length ∧ req.length ≤ n.maxReq ∧
      ∀ resp o, client.finalize cx st resp = .ok (.Ok o) → o.length = cx.s.n_main.val
  /-- Unless `TAGGED`, every call refuses a non-empty tag. -/
  untagged : cx.s.tau ≠ 2#usize → ∀ info : Str, info.length ≠ 0 →
    (∀ key xs rnd o, Loaded cx key → client.blind cx key info xs rnd ≠ .ok (.Ok o)) ∧
    (∀ sk key req o, server.load_sk cx sk = .ok (.Ok key) →
      server.blind_evaluate cx key info req ≠ .ok (.Ok o)) ∧
    ∀ ek x o, LoadedEk cx ek → server.evaluate cx ek info x ≠ .ok (.Ok o)
  /-- `VERIFIABLE` holds exactly if requests have check slots, so that responses end with the check hash. -/
  verifiable : (cx.s.mode ≠ params.MODE_PLAIN ↔ cx.s.n_main.val < cx.s.slots.val) ∧
    n.resp = num(fpBytes) * cx.s.n_main.val + if cx.s.n_main.val < cx.s.slots.val then num(digestBytes) else 0

/-- The client's side. -/
structure Client (cx : params_ctx.Ctx) (n : Sizes) : Prop where
  validateAny : ∀ pk, api.PublicKey.validate_any cx.s.id pk =
    via (keygen.validate cx pk) fun key => good ⟨cx, key⟩
  validate : ∀ pk r, api.PublicKey.validate cx.s.id pk r = via (keygen.validate cx pk) (named cx r)
  fromShort : ∀ b r, api.PublicKey.from_short cx.s.id b r = via (keygen.load_short cx b) (named cx r)
  /-- Only here does the length check refuse more than the entry point, which does not read the proof. -/
  shorten : ∀ pk, api.PublicKey.shorten cx.s.id pk =
    if n.minPk ≤ pk.length ∧ pk.length ≤ n.maxPk then via (keygen.shorten cx pk) good else bad .InvalidKey
  keyRef : ∀ key, api.PublicKey.key_ref ⟨cx, key⟩ ⦃ r => IsRef r cx.s.id key.kid ⦄
  inputsOk : ∀ key count longest, api.PublicKey.inputs_ok ⟨cx, key⟩ count longest ⦃ b =>
    b = true ↔ count = cx.s.n_main ∧ longest.val < 65535 ⦄
  /-- What `inputs_ok` refuses, Blind refuses with the same error. -/
  inputsRefused : ∀ key xs info d, Loaded cx key →
    xs.length ≠ cx.s.n_main.val ∨ (∃ x ∈ xs.val, 65535 ≤ x.length) →
    client.blind cx key info xs d = .ok (.Err .InvalidInput)
  blind : ∀ key xs info rnd d, Same rnd d → api.PublicKey.blind ⟨cx, key⟩ xs info rnd =
    via (client.blind cx key info xs d) fun o => good (o.1, ⟨cx.s.id, false, o.2⟩)
  /-- The first call: Finalize's result, and the session is spent and erased. -/
  finalize : ∀ key st resp r, client.finalize cx st resp = .ok r →
    ∃ r', api.PublicKey.finalize ⟨cx, key⟩ ⟨cx.s.id, false, st⟩ resp =
        .ok (r', erased ⟨cx.s.id, false, st⟩) ∧
      match r with
      | .Ok ds => ∃ bs, r' = .Ok bs ∧ List.Forall₂ Same bs.val ds.val
      | .Err e => r' = .Err (err e)

/-- The server's side. -/
structure Server (cx : params_ctx.Ctx) : Prop where
  load : ∀ sk, api.Server.load cx.s.id sk = via (server.load_sk cx sk) fun key => good (serverOf cx sk key)
  generate : ∀ seed d, Same seed d → api.Server.generate cx.s.id seed =
    via (keygen.generate cx d) fun k => via (server.load_sk cx k.2.deref) fun key =>
      good (serverOf cx k.2.deref key, k.1)
  /-- Without a fault the second computation agrees. That there are two runs shows in the trace only
  (`ApiShows` in Proof/Leak/Code/Defs.lean). -/
  fromSeed : ∀ seed, api.Server.from_seed cx.s.id seed = api.Server.generate cx.s.id seed
  /-- The generated key if `r` is its reference, else nothing. -/
  fromSeedExpecting : ∀ seed r, api.Server.from_seed_expecting cx.s.id seed r =
    Std.bind (api.Server.generate cx.s.id seed) fun
      | .Ok k => open Classical in if IsRef r cx.s.id k.1.key.key.kid then good k else bad .Fault
      | .Err e => bad e
  /-- Whatever two computations of a key pair gave, one is released only if they are equal. -/
  agreed : ∀ a b, api.agreed a b = .ok (if a = b then some a else none)
  twice : ∀ a b, api.twice a b = .ok (match a, b with
    | .Ok x, .Ok y => if x = y then .Ok x else .Err .Fault
    | .Err e, .Err _ => .Err e
    | _, _ => .Err .Fault)
  /-- The last step of `from_seed`, whatever the two runs gave: a server only for a common result that loads. -/
  fromPair : ∀ a b, api.from_pair cx.s.id a b = Std.bind (api.twice a b) fun
    | .Ok k => Std.bind (server.load_sk cx k.2.deref) fun
      | .Ok key => good (serverOf cx k.2.deref key, k.1)
      | .Err _ => bad .Fault
    | .Err e => bad e
  /-- The last step of `from_seed_expecting`, whatever the run gave: both keys must have the
  reference `r`, and the public key must be valid. -/
  expecting : ∀ srv pk r, srv.cx = cx → api.expecting srv pk r = open Classical in
    if IsRef r cx.s.id srv.key.key.kid ∧ api.Server.check_public_key srv pk.deref = good () then
      good (srv, pk) else bad .Fault
  skip : ∀ srv, api.Server.skip_fault_check srv = .ok { srv with check := false }
  toBytes : ∀ srv, api.Server.to_bytes srv = .ok srv.sk
  keyRef : ∀ srv, IsServer cx srv → api.Server.key_ref srv ⦃ r => IsRef r cx.s.id srv.key.key.kid ⦄
  /-- Neither the length check nor the fault check changes a result. -/
  blindEvaluate : ∀ srv req info, IsServer cx srv → api.Server.blind_evaluate srv req info =
    via (server.blind_evaluate cx srv.key info req) good
  /-- For any server value: the length check, the comparison of the copies, BlindEvaluate, then the
  comparisons of the copies and with `again`. -/
  checked : ∀ srv req info (lo hi : Usize), srv.cx = cx → sizes.min_request cx.s = .ok lo →
    sizes.max_request cx.s = .ok hi → api.Server.blind_evaluate srv req info = open Classical in
      if lo.val ≤ req.length ∧ req.length ≤ hi.val then
        if Damaged srv then bad .Fault else via (server.blind_evaluate cx srv.key info req) fun r =>
          if srv.check then Std.bind (api.Server.again srv req info) (srv.conclude r) else good r
      else bad .InvalidRequest
  damaged : ∀ srv, api.Server.damaged srv ⦃ b => b = true ↔ Damaged srv ⦄
  settle : ∀ r o, api.settle r o = if r = o then good r else bad .Fault
  conclude : ∀ srv r o, api.Server.conclude srv r o = open Classical in
    if ¬ Damaged srv ∧ r = o then good r else bad .Fault
  /-- On a request that was answered, `again` is BlindEvaluate with the second copy of the decryption
  key, whatever the two copies hold. -/
  again : ∀ srv req info st st' r, IsServer cx srv →
    server.blind_evaluate cx { srv.key with st } info req = .ok (.Ok r) →
    Std.bind (api.Server.again { srv with key := { srv.key with st }, second := st' } req info) good =
      via (server.blind_evaluate cx { srv.key with st := st' } info req) good
  evaluate : ∀ srv x info r, srv.cx = cx → server.evaluate cx srv.key.ek info x = .ok r →
    api.Server.evaluate srv x info ⦃ r' => match r with
      | .Ok d => ∃ b, r' = .Ok b ∧ Same b d
      | .Err e => r' = .Err (err e) ⦄
  evaluationKey : ∀ srv, srv.cx = cx → api.Server.evaluation_key srv = server.put_ek cx srv.key.ek
  checkPublicKey : ∀ srv pk, IsServer cx srv → api.Server.check_public_key srv pk =
    via (keygen.validate cx pk) fun key =>
      if key.kid = srv.key.key.kid then good () else bad .InvalidKey
  /-- A key is released only if KeyGen on the stored seed gives it together with the stored secret
  key, and it is valid under the stored id. -/
  publicKey : ∀ srv d, srv.cx = cx → num(digestBytes + 2) ≤ srv.sk.length →
    digestBytes d = ((bytesV srv.sk.val).drop 2).take num(digestBytes) → api.Server.public_key srv =
      via (keygen.generate cx d) fun k => open Classical in
        if k.2 = srv.sk ∧ api.Server.check_public_key srv k.1.deref = good () then good k.1 else bad .Fault
  publicKeyValid : ∀ srv, IsServer cx srv → api.Server.public_key srv ⦃ r => ∀ pk, r = .Ok pk →
    api.Server.check_public_key srv pk.deref = good () ⦄
  /-- A generated server returns the key that was generated. -/
  publicKeyAgain : ∀ seed srv pk, api.Server.generate cx.s.id seed = good (srv, pk) →
    api.Server.public_key srv = good pk

/-- Evaluation-only keys. -/
structure Evaluator (cx : params_ctx.Ctx) : Prop where
  load : ∀ b, api.Evaluator.load cx.s.id b = via (server.load_ek cx b) fun ek => good ⟨cx, ek⟩
  keyRef : ∀ ek, api.Evaluator.key_ref ⟨cx, ek⟩ ⦃ r => IsRef r cx.s.id ek.kid ⦄
  evaluate : ∀ ek x info r, server.evaluate cx ek info x = .ok r →
    api.Evaluator.evaluate ⟨cx, ek⟩ x info ⦃ r' => match r with
      | .Ok d => ∃ b, r' = .Ok b ∧ Same b d
      | .Err e => r' = .Err (err e) ⦄
  verify : ∀ ek x info out r, LoadedEk cx ek → server.evaluate cx ek info x = .ok r →
    api.Evaluator.verify ⟨cx, ek⟩ x info out ⦃ b =>
      b = true ↔ ∃ d, r = .Ok d ∧ bytesV out.val = digestBytes d ⦄

/-- What does not depend on the suite. -/
structure Common : Prop where
  /-- `Same` is the graph of a bijection, so uniform bytes give a uniform digest. -/
  same : ∃ e : DigestArr ≃ Words, ∀ b d, Same b d ↔ e b = d
  sameBytes : ∀ a b, api.same_bytes a b ⦃ r => r = true ↔ a = b ⦄
  parseRef : ∀ b, api.parse_ref b ⦃ r => match r with
    | .Ok x => x.val = b.val
    | .Err e => b.length ≠ num(digestBytes + 1) ∧ e = .Deserialize ⦄
  /-- The derivation of SPEC 9.1: the first digest of the hash. -/
  deriveSeed : ∀ id master label, api.derive_seed id master label ⦃ r => match r with
    | .Ok seed => num(digestBytes) ≤ master.length ∧ bytesV seed.val = encD (Hash.digest (hashFn
        ("Sylvanite-v1-DeriveKey".toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0, id.bv] ++
          Hash.bytes [BitVec.ofNat 64 master.length] ++ bytesV master.val ++ bytesV label.val)))
    | .Err e => master.length < num(digestBytes) ∧ e = .InvalidInput ⦄
  /-- Every call of finalize that returns spends and erases the session. -/
  spends : ∀ k s resp o, api.PublicKey.finalize k s resp = .ok o → o.2 = erased s
  /-- A spent session, or one of another suite, gives nothing, whatever the response. -/
  spent : ∀ k s resp, s.used = true ∨ s.id ≠ k.cx.s.id →
    api.PublicKey.finalize k s resp = .ok (.Err .Verify, erased s)
  finalizeOne : ∀ k s resp r s', api.PublicKey.finalize k s resp = .ok (r, s') →
    api.PublicKey.finalize_one k s resp = .ok (match r with
      | .Ok bs => bs.val.head?.elim (.Err .Verify) .Ok
      | .Err e => .Err e, s')
  eraseSession : ∀ s, api.Session.erase s = .ok (erased s)
  eraseServer : ∀ s, api.Server.erase s = .ok (erasedServer s)
  eraseEvaluator : ∀ s, api.Evaluator.erase s = .ok { s with ek := erasedEk s.ek }
  /-- Unknown suite ids are refused. -/
  unknown : ∀ id : U8, id.val < 2 ∨ 5 < id.val →
    (∀ pk, api.PublicKey.validate_any id pk = bad .InvalidKey) ∧
    (∀ pk r, api.PublicKey.validate id pk r = bad .InvalidKey) ∧
    (∀ pk, api.PublicKey.shorten id pk = bad .InvalidKey) ∧
    (∀ b r, api.PublicKey.from_short id b r = bad .InvalidKey) ∧
    (∀ s, api.Server.generate id s = bad .KeyGen) ∧ (∀ s, api.Server.from_seed id s = bad .KeyGen) ∧
    (∀ b, api.Server.load id b = bad .Deserialize) ∧ ∀ b, api.Evaluator.load id b = bad .Deserialize

/-- In suite `s` the API makes these calls of the entry points. This is the first part of `Verdict` (Spec/Code/Api.lean). -/
def Refines (s : params.Suite) (n : Sizes) : Prop :=
  ∃ cx, params_ctx.Ctx.new s = .ok cx ∧ cx.s = s ∧
    Lengths cx n ∧ Shape cx n ∧ Client cx n ∧ Server cx ∧ Evaluator cx

/-! ### Statements on API calls alone -/

/-- `srv` and `pk` came from one of the three generators. -/
def Generated (id : U8) (srv : api.Server) (pk : Buf) : Prop := ∃ seed,
  api.Server.generate id seed = good (srv, pk) ∨ api.Server.from_seed id seed = good (srv, pk) ∨
    ∃ r, api.Server.from_seed_expecting id seed r = good (srv, pk)

/-- Whenever Blind under `key` succeeds and `eval` is defined at every input, the server answers,
Finalize returns the values of `eval`, and every later Finalize is refused. -/
def Agree (key : api.PublicKey) (srv : api.Server) (eval : Str → Str → Out DigestArr) : Prop :=
  ∀ xs info rnd req s, key.blind xs info rnd = good (req, s) →
    ∀ outs, List.Forall₂ (fun (x : Buf) o => eval x.deref info = good o) xs.val outs →
      ∃ resp res s', srv.blind_evaluate req.deref info = good resp ∧
        key.finalize s resp.deref = .ok (.Ok res, s') ∧ res.val = outs ∧
        ∀ resp', key.finalize s' resp' = .ok (.Err .Verify, erased s')

/-- A generated key passes through every encoding under one reference, and all forms agree. -/
def ApiCorrect (id : U8) : Prop := ∀ srv pk, Generated id srv pk →
  ∃ r key short key' sk ek ev,
    srv.key_ref = .ok r ∧ srv.public_key = good pk ∧ srv.check_public_key pk.deref = good () ∧
    api.PublicKey.validate id pk.deref r = good key ∧ api.PublicKey.validate_any id pk.deref = good key ∧
    api.PublicKey.shorten id pk.deref = good short ∧
    api.PublicKey.from_short id short.deref r = good key' ∧
    key.key_ref = .ok r ∧ key'.key_ref = .ok r ∧
    srv.to_bytes = .ok sk ∧ api.Server.load id sk.deref = good srv ∧
    srv.evaluation_key = .ok ek ∧ api.Evaluator.load id ek.deref = good ev ∧ ev.key_ref = .ok r ∧
    (∀ x info out, ev.verify x info out ⦃ b => b = true ↔ ∃ y, ev.evaluate x info = good y ∧ y.val = out.val ⦄) ∧
    ∀ k ∈ [key, key'], ∀ s ∈ [srv, { srv with check := false }],
      ∀ e ∈ [srv.evaluate, ev.evaluate], Agree k s e

/-- Objects that the constructors return for the suite id `id`. -/
def IsKey (id : U8) (k : api.PublicKey) : Prop :=
  (∃ b, api.PublicKey.validate_any id b = good k) ∨ (∃ b r, api.PublicKey.validate id b r = good k) ∨
    ∃ b r, api.PublicKey.from_short id b r = good k

def IsSrv (id : U8) (s : api.Server) : Prop := ∃ s₀,
  ((∃ b, api.Server.load id b = good s₀) ∨ ∃ pk, Generated id s₀ pk) ∧
    (s = s₀ ∨ s₀.skip_fault_check = .ok s)

/-- Every call on objects that the constructors return returns, whatever bytes it is given. `Common` covers the remaining
functions, and Finalize on a spent session or under a key of another suite. -/
structure Total (id : U8) : Prop where
  validateAny : ∀ b, Returns (api.PublicKey.validate_any id b)
  validate : ∀ b r, Returns (api.PublicKey.validate id b r)
  shorten : ∀ b, Returns (api.PublicKey.shorten id b)
  fromShort : ∀ b r, Returns (api.PublicKey.from_short id b r)
  key : ∀ k, IsKey id k → Returns k.key_ref ∧ (∀ a b, Returns (k.inputs_ok a b)) ∧
    (∀ xs info rnd, Returns (k.blind xs info rnd)) ∧
    ∀ xs info rnd req s k' resp, k.blind xs info rnd = good (req, s) → IsKey id k' →
      Returns (k'.finalize s resp) ∧ Returns (k'.finalize_one s resp)
  generate : ∀ seed, Returns (api.Server.generate id seed) ∧ Returns (api.Server.from_seed id seed) ∧
    ∀ r, Returns (api.Server.from_seed_expecting id seed r)
  load : ∀ b, Returns (api.Server.load id b)
  server : ∀ s, IsSrv id s → Returns s.key_ref ∧ Returns s.public_key ∧ Returns s.to_bytes ∧
    Returns s.evaluation_key ∧ (∀ b, Returns (s.check_public_key b)) ∧
    ∀ a b, Returns (s.blind_evaluate a b) ∧ Returns (s.evaluate a b)
  evaluator : ∀ b, Returns (api.Evaluator.load id b) ∧ ∀ e, api.Evaluator.load id b = good e →
    Returns e.key_ref ∧ ∀ x info, Returns (e.evaluate x info) ∧ ∀ out, Returns (e.verify x info out)

end Sylvanite.Impl.Api
