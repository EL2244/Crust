import Replay
import RimeKem
import Refine.Mldsa.Abs
import Rust.Ogive.Funs
import Rust.OgiveHash.Funs
import Rust.AllLiveHash.Funs
import Rust.NunatakHash.Funs
import Rust.RimeHash.Funs
/-! The translated crate ogive on code/ogive/vectors/runs.txt, step for step as tests/vectors.rs of the crate: key
generation, Recover, a pool, a block and lists to a signature, by the public calls. The outside calls are the translated hashes and
ML-DSA, and the test's own ML-KEM. The signature must pass FIPS 204's Verify in Lean, and fail it on another message. CASE names
the form and the row. The controls flip a bit of byte K of a message on its way ("PHASE STEP to|from PARTY wire K"). -/
open Aeneas Aeneas.Std Replay ogive

instance : rime_hash.Ext := {}
instance : all_live_hash.Ext := {}
/-- Calls that the crate does not reach stop the run. -/
instance : rime.Ext where
  hash_shake256 := rime_hash.hash.shake256
  hash_shake128 := rime_hash.hash.shake128
  hash_f := rime_hash.hash.f
  ext_identity := rime_hash.ext.identity
  ext_sign := rime_hash.ext.sign
  ext_verify := rime_hash.ext.verify
  ext_verify_stock := rime_hash.ext.verify_stock
  ext_kem_public d := .ok (vec ⟨RimeKem.publicKey (ofArray d).data⟩)
  ext_kem_valid k := .ok (RimeKem.valid (ofSlice k).data)
  ext_encaps k m := let x := RimeKem.encaps (ofSlice k).data (ofArray m).data; .ok (vec ⟨x.1⟩, array _ ⟨x.2⟩)
  ext_decaps d c := .ok (array _ ⟨RimeKem.decaps (ofArray d).data (ofSlice c).data⟩)
  shaped_math_key_check _ _ := .fail .panic
  shaped_constants _ _ := .fail .panic
  shaped_math_short_table _ := .fail .panic
instance : all_live.Ext where
  hash_h := all_live_hash.hash.h
  hash_commit _ _ _ := .fail .panic
  hash_commit_pad _ _ _ _ _ := .fail .panic
  ext_kem_public _ := .fail .panic
  hash_secret _ _ _ := .fail .panic
  hash_deal _ _ _ _ _ := .fail .panic
  hash_parcel_tag _ _ _ _ := .fail .panic
  hash_parcel_pad _ _ := .fail .panic
  ext_encaps _ _ := .fail .panic
  ext_kem_valid _ := .fail .panic
  hash_matrix _ := .fail .panic
  hash_dealing _ _ _ := .fail .panic
  hash_parcel_digest _ := .fail .panic
  ext_KEM := .fail .panic
  ext_decaps _ _ := .fail .panic
  hash_group _ := .fail .panic
  hash_token _ _ _ _ := .fail .panic
  hash_nonce _ _ _ := .fail .panic
  hash_seed _ := .fail .panic
  hash_session _ _ _ _ := .fail .panic
  hash_label _ _ := .fail .panic
  hash_pad _ _ _ _ := .fail .panic
  hash_coins _ _ _ := .fail .panic
  hash_mask _ _ _ _ := .fail .panic
instance : nunatak.Ext where
  hash_coin_words := nunatak_hash.hash.coin_words
  hash_oracle_words := nunatak_hash.hash.oracle_words
  hash_stream _ _ _ _ := .fail .panic
  hash_nonce_piece _ _ _ := .fail .panic
  hash_attempt_piece _ _ _ := .fail .panic
  hash_eta _ _ _ := .fail .panic
  hash_digest _ _ := .fail .panic
  hash_coin_head _ _ := .fail .panic
  hash_point_words _ _ := .fail .panic
  hash_weight_words _ _ := .fail .panic
  hash_mac _ _ _ := .fail .panic
  hash_key_masks _ _ := .fail .panic
  hash_chi _ _ := .fail .panic
  hash_tag_masks _ _ _ := .fail .panic
  hash_eta_key _ _ _ := .fail .panic
  hash_sid _ := .fail .panic
  hash_pad_name _ _ := .fail .panic
  ext_EK_LEN := .fail .panic
  ext_CT_LEN := .fail .panic
  ext_public_key _ := .fail .panic
  ext_encapsulate _ _ := .fail .panic
  ext_decapsulate _ _ := .fail .panic
  hash_point_residues _ _ := .fail .panic
  hash_oracle_residues _ _ _ := .fail .panic
  hash_weight_residues _ _ := .fail .panic
  hash_coin_residues _ := .fail .panic
  hash_below_q _ := .fail .panic
  hash_hedge _ _ _ := .fail .panic
  hash_coins _ _ := .fail .panic
  hash_online_mac_key _ _ := .fail .panic
  hash_uniform _ _ := .fail .panic
  hash_below _ _ _ := .fail .panic
instance : ogive_hash.Ext := {}
instance : ogive.Ext where
  frame_Framed_new form tag := do let f ← ogive_hash.frame.Framed.new form tag; .ok ⟨f.sponge⟩
  frame_Framed_part f x := do let f ← ogive_hash.frame.Framed.part ⟨f.sponge⟩ x; .ok ⟨f.sponge⟩
  frame_Framed_open f := ogive_hash.frame.Framed.open ⟨f.sponge⟩

abbrev Bytes := alloc.vec.Vec U8
/-- The phase, the step in it and all messages so far, as the meter hashes them. -/
structure Meter where
  phase : Nat := 0
  step : Nat := 0
  log : ByteArray := .empty
abbrev Run := StateT Meter Play

def le64 (n : Nat) : ByteArray := ⟨Array.ofFn fun i : Fin 8 => (n / 256 ^ i.val).toUInt8⟩
def half (n : Nat) : U16 := ⟨BitVec.ofNat 16 n⟩
def seed (n : Usize) (purpose : String) (party counter : Nat) : Std.Array U8 n :=
  array n ⟨RimeKem.shake256 ("harness/seed".toUTF8 ++ le64 counter ++ s!"vectors 1/{purpose}/{party}".toUTF8).data n.val⟩
def reason : Abort → String
  | .Malformed => "Malformed" | .Coordinator => "Coordinator" | .Party j => s!"Party {j.val}" | .Nobody => "Nobody"
  | .Refused => "Refused" | .KeyCheck => "KeyCheck"
def opened {α} (what : String) : core.result.Result α Abort → Play α | .Ok a => pure a | .Err e => throw s!"{what}: {reason e}"
def sure {α} (what : String) (r : Result (core.result.Result α Abort)) : Play α := call r >>= opened what
def moved {α σ} (what : String) (r : Result (core.result.Result α Abort × σ)) : Play (α × σ) := do
  let (a, s) ← call r; pure (← opened what a, s)
def start (phase : Nat) : Run Unit := modify fun m => { m with phase, step := 0 }
/-- A message on its way. A bit of it is changed if the control names it, and it enters the transcript as it arrives. -/
def carry (step party : Nat) (up : Bool) (b : Bytes) : Run Bytes := do
  let phase := (← get).phase
  let x := ofVec b
  let x := match (← getThe Cursor).flip.dropPrefix? s!"{phase} {step} {if up then "from" else "to"} {party} wire" with
    | some k => let i := k.trimAscii.toNat?.getD 0; x.set! i (x[i]! ^^^ 1)
    | none => x
  modify fun m => { m with log := m.log ++ ⟨#[phase.toUInt8, if up then 1 else 0]⟩ ++ le64 step ++ le64 party ++ le64 x.size ++ x }
  pure (vec x)
def deliver (ids : List Nat) (requests : List Bytes) : Run (Nat × List Bytes) := do
  let step ← modifyGet fun m => (m.step, { m with step := m.step + 1 })
  pure (step, ← (ids.zip requests).mapM fun (i, b) => carry step i false b)
/-- One round: the requests go out, each party takes its step, and the replies come back. -/
def exchange {σ τ} (ids : List Nat) (states : List σ) (requests : List Bytes) (step : Nat → σ → Slice U8 → Play (τ × Bytes)) :
    Run (List τ × Slice Bytes) := do
  let (n, requests) ← deliver ids requests
  let done ← (ids.zip (states.zip requests)).mapM fun (i, s, b) => (step i s b.deref : Play _)
  pure (done.map (·.1), sliceOf (← (ids.zip done).mapM fun (i, x) => carry n i true x.2))

/-- Run number count of key generation, whose steps count on from the run before. It gives the recovery data, or none if a share
fails the key check. -/
def keyRun (own : List (Std.Array U8 32#usize)) (d : Slice U8) (count : Nat) : Run (Option Bytes) := do
  let ids := List.range own.length
  let mut relay ← sure "relay" (keygen.Relay.new d)
  let (runs, messages) ← exchange ids own (ids.map fun _ => vec .empty) fun i s _ =>
    sure "start" (keygen.KeyGen.start s d (seed _ "run" i count))
  let mut runs := runs.map some
  let mut messages := messages
  for _ in [:4] do
    let (replies, next) ← moved "round" (relay.round messages)
    relay := next
    let (n, requests) ← deliver ids replies.val
    let done ← (runs.zip requests).mapM fun (r, b) => do call ((← given "run" r).reply b.deref)
    let mut sent := []
    for (i, x) in ids.zip done do
      match x with
      | .Ok (.Round r m) => sent := sent ++ [(some r, ← carry n i true m)]
      | .Ok (.Certified m) => sent := sent ++ [(none, ← carry n i true m)]
      | .Err _ => pure ()
    match done.findSome? fun x => match x with | .Err e => some (e : Abort) | _ => none with
    | some Abort.KeyCheck => return none
    | some e => throw s!"reply: {reason e}"
    | none => runs := sent.map (·.1); messages := sliceOf (sent.map (·.2))
  some <$> sure "finish" (relay.finish messages)
partial def keyData (own : List (Std.Array U8 32#usize)) (d : Slice U8) (count : Nat) : Run Bytes := do
  if count = 64 then throw "no run passed the key check"
  match ← keyRun own d count with
  | some data => pure data
  | none => keyData own d (count + 1)

partial def poolRounds (ids : List Nat) (signers : List signer.Signer) (relay : relay.PoolRelay) (states : List making.Making)
    (replies : Slice Bytes) : Run (List pool.Pool × seen.Seen) := do
  let (requests, relay) ← moved "pool round" (ogive.relay.PoolRelay.impl.round relay replies)
  if ← call relay.finished then
    let (_, requests) ← deliver ids requests.val
    let pools ← (signers.zip (states.zip requests)).mapM fun (s, m, b) => do
      match ← sure "keep" (m.step s b.deref) with | .Kept p => pure p | .Round .. => throw "the pool goes on"
    return (pools, ← sure "seen" relay.seen)
  let (states, replies) ← exchange ids (signers.zip states) requests.val fun _ (s, m) b => do
    match ← sure "step" (m.step s b) with | .Round m x => pure (m, x) | .Kept _ => throw "the pool ended early"
  poolRounds ids signers relay states replies

abbrev Call := keeper.Keeper → Slice U8 → Result (core.result.Result Bytes Abort × keeper.Keeper)
def answer (what : String) (f : Call) (_ : Nat) (k : keeper.Keeper) (b : Slice U8) : Play (keeper.Keeper × Bytes) :=
  Prod.swap <$> moved what (f k b)
partial def steps (three : Bool) (ids : List Nat) (c : coordinator.Coordinator) (ks : List keeper.Keeper) (s : session.Session)
    (replies : Slice Bytes) : Run (Option Bytes × coordinator.Coordinator × List keeper.Keeper) := do
  let (next, c) ← moved "session" (s.step c replies)
  match next with
  | .Test s x =>
    let (ks, r) ← exchange ids ks x.val (answer "test" (if three then stage.Keeper.score else chain.Keeper.flags))
    steps three ids c ks s r
  | .Call s x =>
    let (ks, r) ← exchange ids ks x.val (answer "call" (if three then stage.Keeper.release else chain.Keeper.call))
    steps three ids c ks s r
  | .Spent n =>
    let (_, x) ← deliver ids (ids.map fun _ => vec (ofArray n))
    pure (none, c, ← (ks.zip x).mapM fun (k, b) => (call (k.close (array _ (ofVec b))) : Play _))
  | .Released sig x =>
    if x.val.isEmpty then return (sig, c, ks)
    let (_, x) ← deliver ids x.val
    pure (sig, c, ← (ks.zip x).mapM fun (k, b) => (if three then Prod.snd <$> moved "reclaim" (stage.Keeper.reclaim k b.deref)
      else Prod.snd <$> moved "call" (chain.Keeper.call k b.deref) : Play _))
partial def sign (three : Bool) (ids : List Nat) (pool : Std.Array U8 16#usize) (set approvers slots : Nat) (ctx msg : Slice U8)
    (c : coordinator.Coordinator) (ks : List keeper.Keeper) : Run Bytes := do
  if c.free.val.isEmpty ∨ three ∧ (← sure "left" (c.left pool)).2.val = 0 then throw "the stock ran out"
  let ((s, ask), c) ← moved "list" (session.Coordinator.list c pool (half approvers) ⟨usize 12, usize 5, usize 4, usize slots⟩ ctx msg)
  let (ks, r) ← exchange ids ks (ids.map fun _ => ask) fun i k b => answer "list" (fun k b =>
    if approvers.testBit i then list.Keeper.list k b c.g.did c.g.gid (half (i + 1)) (half set) ctx msg else list.Keeper.help k b) i k b
  match ← steps three ids c ks s r with
  | (some sig, _) => pure sig
  | (none, c, ks) => sign three ids pool set approvers slots ctx msg c ks

/-- The streams of the test's own Keccak, which is faster than the specification's and is compared with it at some places. -/
def stream (f : RimeKem.Bytes → Nat → RimeKem.Bytes) (y : Common.Bytes) (i : Nat) : Fin 256 :=
  .ofNat 256 (f (y.toArray.map (·.val.toUInt8)) (i + 1))[i]!.toNat
def xof : Fips204.Xof := ⟨stream RimeKem.shake256, stream RimeKem.shake128⟩
def agrees (y : Common.Bytes) : Bool :=
  [0, 135, 136, 167, 168, 400].all fun i => xof.H y i = Fips204.real.H y i ∧ xof.G y i = Fips204.real.G y i

def whole (kind : String) (row : Nat) : Run Unit := do
  let (form, t, n, team, slots) : params.Form × Nat × Nat × Nat × Nat :=
    if kind = "Three" then (.Three, 2, 3, 0, 0) else if kind = "Pairs" then (.Pairs, 3, 4, 3, 0) else (.Slots, 3, 4, 5, 3)
  let three := kind = "Three"
  let own := (List.range n).map fun i => seed 32#usize "seed" i 0
  let keys ← own.mapM fun s => (sure "identity" (describe.identity_key s) : Play _)
  let r ← given "row" (← call (params.Row.find (byte row.toUInt8)))
  let d := (← call (describe.describe form r (byte t.toUInt8) (half team) (slice "demo".toUTF8) (sliceOf keys))).deref
  let data ← keyData own d 0
  let (_, copies) ← deliver (List.range n) (own.map fun _ => data)
  let signers ← (own.zip copies).mapM fun (s, x) => (sure "recover" (load.Signer.recover s d x.deref) : Play _)
  let g ← sure "group" (record.group d data.deref)
  let set := 2 ^ n - 1
  let c ← sure "coordinator" (coordinator.Coordinator.new g (half set))
  start 1
  let (relay, request) ← sure "begin" (relay.PoolRelay.begin g (half set) (half 16) (half (if three then 32 else 0)))
  let ids := relay.places.val.map (·.val - 1)
  let signers ← ids.mapM fun i => (given "signer" signers[i]? : Play _)
  let (states, replies) ← exchange ids signers (ids.map fun _ => request) fun i s b =>
    sure "toss" (making.Signer.toss s b (seed _ "pool" i 0))
  let (pools, seen) ← poolRounds ids signers relay states replies
  let ks ← (signers.zip pools).mapM fun (s, p) => (do Prod.snd <$> moved "keep" ((← call (keeper.Keeper.new s)).keep p) : Play _)
  let (pool, c) ← moved "keep" (c.keep seen)
  start 1
  let ((b, ask), c) ← moved "commit" (c.commit pool (usize 12))
  let (ks, r) ← exchange ids ks (ids.map fun _ => ask) (answer "commit" block.Keeper.commit)
  let (b, asks) ← sure "committed" (b.committed c r)
  let (ks, r) ← exchange ids ks asks.val (answer "open" block.Keeper.open)
  let (take, c) ← moved "opened" (b.opened c r)
  let (_, takes) ← deliver ids (ids.map fun _ => take)
  let ks ← (ks.zip takes).mapM fun (k, x) => (Prod.snd <$> moved "take" (block.Keeper.take k x.deref) : Play _)
  start 2
  let ctx := slice "ctx".toUTF8
  let msg := slice "a message".toUTF8
  let sig ← sign three ids pool set (2 ^ t - 1) slots ctx msg c ks
  expect s!"transcript {kind} {row}" ⟨RimeKem.shake256 (← get).log.data 32⟩
  expect s!"signature {kind} {row}" ⟨RimeKem.shake256 (ofVec sig).data 32⟩
  let verdict (m : Slice U8) := Fips204.verify Fips204.ml65 xof Refine.Mldsa.used (Rust.bytes g.pk.val) (Rust.bytes m.val)
    (Rust.bytes sig.val) (Rust.bytes ctx.val)
  unless agrees ((Rust.bytes sig.val).take 300) ∧ verdict msg = some (some true) do throw "Verify refused"
  unless verdict ctx = some (some false) do throw "Verify took another message"

def main (args : List String) : IO UInt32 := do
  let [kind, row] := ((← IO.getEnv "CASE").getD "Pairs 13").splitOn " " | return 2
  play (Prod.fst <$> (whole kind row.toNat!).run {}) args
