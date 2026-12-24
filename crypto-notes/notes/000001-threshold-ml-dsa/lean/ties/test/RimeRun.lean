import Lean.Data.Json
import Replay
import RimeKem
import Rust.Rime.Funs
import Rust.RimeHash.Funs
import Rust.RimeHost.Funs
import Refine.Mldsa.Abs
/-! RimeRun FILE LINE...: plays these lines of rime's vectors/transcripts.jsonl on the translated code, from key generation
to a signature, with the translated hashes and ML-DSA. Each message must have the recorded length and digest, and FIPS
204's Verify in Lean must accept the signature. With CHANGE set, one bit of the message changes, and the run must differ.
The open form (suite 9) runs on its public signer and coordinator, which must also refuse stored replies and a second batch. -/
open Aeneas Aeneas.Std rime Lean
open Replay (sliceOf slice vec array ofSlice ofVec ofArray run hex unhex)

def kem (f : RimeKem.Bytes → α) (b : ByteArray) : α := f b.data
instance : rime_hash.Ext := {}
instance : rime.Ext where
  hash_shake256 := rime_hash.hash.shake256
  hash_shake128 := rime_hash.hash.shake128
  hash_f := rime_hash.hash.f
  ext_identity := rime_hash.ext.identity
  ext_sign := rime_hash.ext.sign
  ext_verify := rime_hash.ext.verify
  ext_verify_stock := rime_hash.ext.verify_stock
  ext_kem_public d := .ok (vec ⟨kem RimeKem.publicKey (ofArray d)⟩)
  ext_kem_valid k := .ok (kem RimeKem.valid (ofSlice k))
  ext_encaps k m := let x := RimeKem.encaps (ofSlice k).data (ofArray m).data; .ok (vec ⟨x.1⟩, array _ ⟨x.2⟩)
  ext_decaps d c := .ok (array _ ⟨RimeKem.decaps (ofArray d).data (ofSlice c).data⟩)
  shaped_math_key_check _ _ := .fail .panic
  shaped_constants _ _ := .fail .panic
  shaped_math_short_table _ := .fail .panic

abbrev Text := alloc.vec.Vec U8
abbrev Play := StateT (Array (String × Text)) (Except String)
def got (r : Result α) : Play α := run r
def taken (r : core.result.Result α Abort) : Play α := match r with | .Ok x => pure x | .Err _ => throw "a call refused"
def call (r : Result (core.result.Result α Abort)) : Play α := got r >>= taken
def step (r : Result (core.result.Result α Abort × σ)) : Play (α × σ) := do let x ← got r; return (← taken x.1, x.2)
def note (label : String) (who : List Nat) (l : List Text) : Play Unit := modify (· ++ (who.zip l).toArray.map fun x => (s!"{label}/{x.1}", x.2))
def party (i : Nat) : U16 := ⟨BitVec.ofNat 16 i⟩
def digest (b : ByteArray) : String := hex ⟨(RimeKem.sha256 b.data).extract 0 16⟩
/-- The requests, a call of each signer on its state, and the values. -/
def turn (label : String) (who : List Nat) (states : List σ) (requests : List Text) (f : σ → Slice U8 → Play (τ × Text)) :
    Play (List τ × List Text) := do
  note s!"{label}/request" who requests
  let out ← (states.zip requests).mapM fun x => f x.1 x.2.deref
  note s!"{label}/value" who (out.map (·.2))
  return out.unzip

section
variable (seed : ByteArray)
def fresh (n : Usize) (label : String) : Std.Array U8 n := array n ⟨RimeKem.shake256 (seed ++ label.toUTF8).data n.val⟩
def makeKey (byte t n : Nat) : Play (Text × Text) := do
  let all := (List.range n).map (· + 1)
  let keys ← all.mapM fun i => call (describe.identity_key (fresh seed _ s!"identity/{i}"))
  let some suite ← got (params.Suite.of (Replay.byte (byte % 32).toUInt8)) | throw "no suite"
  let d ← got (describe.describe_with suite ⟨false, byte ≥ 64, party 0⟩ (Replay.byte t.toUInt8) (slice "test".toUTF8) (sliceOf keys))
  let mut relay ← call (keygen.Relay.new d.deref)
  let mut (runs, messages) := (← all.mapM fun i => call (keygen.KeyGen.start (fresh seed _ s!"identity/{i}") d.deref (fresh seed _ s!"run/{i}"))).unzip
  for k in [1, 2, 3, 4] do
    note s!"keygen/{k}/party" all messages
    let (replies, next) ← step (keygen.Relay.round relay (sliceOf messages))
    relay := next
    note s!"keygen/{k}/reply" all replies.val
    let out ← (runs.zip replies.val).mapM fun x => call (keygen.KeyGen.reply x.1 x.2.deref)
    runs := out.filterMap fun | .Round a _ => some a | _ => none
    messages := out.map fun | .Round _ m => m | .Certified m => m
  note "keygen/certify" all messages
  let data ← call (keygen.Relay.finish relay (sliceOf messages))
  modify (·.push ("recovery-data", data))
  return (d, data)
variable (g : group.Group) (who : List Nat) (x : List session.Signer) (ctx msg : Slice U8)
def respond (s : Nat) (t : coordinator.Session) (bits : List Text) (flagged : List session.Flagged) : Play (Option Text) := do
  let (some requests, t) ← step (coordinator.Session.flagged t g (sliceOf bits)) | return none
  let (_, values) ← turn s!"{s}/respond" who (x.zip flagged) requests.val fun y b => return ((), ← call (session.Signer.respond_to y.1 y.2 b))
  return (← step (coordinator.Session.responded t g (sliceOf values))).1
def finish (s near host : Nat) (flags : Bool) (t : coordinator.Session) (kept : List session.Committed) (requests : List Text) :
    Play (Option Text) := do
  let set := party (who.map fun i => 2 ^ (i - 1)).sum
  let reveal (y : session.Signer × session.Committed) (b : Slice U8) := do
    call (session.Signer.reveal y.1 (← call (session.Signer.read_reveal y.1 y.2 b)) g.gid set ctx msg)
  if host ≠ 0 then
    let [a, b] := (if who.head? = some host then id else List.reverse) (who.zip (x.zip (kept.zip requests))) | throw "two signers"
    let order (mine theirs : Text) := sliceOf (if who.head? = some host then [mine, theirs] else [theirs, mine])
    let (z, early) ← reveal (a.2.1, a.2.2.1) a.2.2.2.deref
    let request ← call (pair.Session.pair_request t g (party a.1) b.2.2.2.deref early.deref)
    note s!"{s}/both/request" [b.1] [request]
    let (q, other) ← call (pair.Signer.read_pair b.2.1 b.2.2.1 request.deref)
    let reply ← call (pair.Signer.reveal_and_sign b.2.1 q g.gid set ctx msg other.deref)
    note s!"{s}/both/value" [b.1] [reply]
    let (second, third) ← call (pair.Session.split_reply t (party b.1) reply.deref)
    let (requests, t) ← step (coordinator.Session.revealed t g (order early second))
    let some r := requests.val[who.idxOf host]? | throw "no request"
    return (← step (coordinator.Session.signed t g (order (← call (session.Signer.sign a.2.1 z r.deref)) third))).1
  let (revealed, values) ← turn s!"{s}/reveal" who (x.zip kept) requests reveal
  if near ≠ 0 then
    let (request, t) ← step (coordinator.Session.revealed_first t g (sliceOf values) (party near))
    let all : List (Nat × session.Signer × session.Revealed) := who.zip (x.zip revealed)
    let some a := all.find? (·.1 = near) | throw "no near signer"
    let (_, [first]) ← turn s!"{s}/sign" [near] [a.2] [request] fun y b => do
      let o ← call (wanted.Signer.sign_wanted y.1 y.2 b); return ((), o.1) | throw "no value"
    let picks := (← call (wanted.Signer.sign_wanted a.2.1 a.2.2 request.deref)).2
    let (some requests, t) ← step (coordinator.Session.follow t g first.deref picks) | return none
    let rest := all.filter (·.1 ≠ near)
    let (_, values) ← turn s!"{s}/sign" (rest.map (·.1)) (rest.map (·.2)) requests.val fun y b => do
      let o ← call (wanted.Signer.sign_wanted y.1 y.2 b); return ((), o.1)
    return (← step (coordinator.Session.signed t g (sliceOf (values.insertIdx (who.idxOf near) first)))).1
  let (requests, t) ← step (coordinator.Session.revealed t g (sliceOf values))
  if flags then
    let (flagged, bits) ← turn s!"{s}/sign" who (x.zip revealed) requests.val fun y b => call (session.Signer.flag y.1 y.2 b)
    respond g who x s t bits flagged
  else
    let (_, values) ← turn s!"{s}/sign" who (x.zip revealed) requests.val fun y b => return ((), ← call (session.Signer.sign y.1 y.2 b))
    return (← step (coordinator.Session.signed t g (sliceOf values))).1
def sign (near host : Nat) (flags : Bool) : Play Text := do
  let mut (offers, handles) := (← (who.zip x).mapM fun y => got (session.Signer.offer y.2 (fresh seed _ s!"handle/{y.1}/0"))).unzip
  note "offer" who handles
  for s in [:64] do
    let (t, requests) ← call (coordinator.Session.begin g (party (who.map fun i => 2 ^ (i - 1)).sum) (sliceOf handles)
      (sliceOf (who.map fun i => fresh seed _ s!"salt/{i}/{s}")))
    let (both, values) ← turn s!"{s}/commit" who (who.zip (x.zip offers)) requests.val fun y b => do
      let o ← call (session.Signer.commit y.2.1 y.2.2 b (fresh seed _ s!"handle/{y.1}/{s + 1}")); return ((o.1, o.2.1), o.2.2)
    offers := both.map (·.2)
    let (next, t) ← step (coordinator.Session.committed t g (sliceOf values))
    handles := next.val
    let (requests, t) ← step (coordinator.Session.reveal t ctx msg)
    if let some sig ← finish g who x ctx msg s near host flags t (both.map (·.1)) requests.val then return sig
  throw "no signature"
open open_link in
/-- One session of the open form. Before each call on replies, a stored reply of the step before stands for the first one, and
must be refused. The run goes on from the coordinator that this call leaves. -/
def signOpen (n host : Nat) (x : List OpenSigner) : Play Text := do
  let set := party (who.map fun i => 2 ^ (i - 1)).sum
  let none : Text := vec .empty
  let refused {α : Type} (what : String) (r : Result (core.result.Result α Abort × OpenCoordinator)) : Play OpenCoordinator := do
    let (.Err .Refused, k) ← got r | throw s!"{what} was not refused"
    return k
  let stale {α : Type} (k : OpenCoordinator) (place : Nat) (old due : List Text) (f : OpenCoordinator → Slice Text → Result (core.result.Result α Abort × OpenCoordinator)) :
      Play (α × OpenCoordinator) := do
    let (some i, some a, some b) := (who[place]?, old[place]?, due[place]?) | throw "no place"
    if (← got (k.answers g (party i) a.deref)) ∨ !(← got (k.answers g (party i) b.deref)) then throw "answers is wrong"
    step (f (← refused "a stored reply" (f k (sliceOf (due.set place a)))) (sliceOf due))
  let names := sliceOf (who.map fun i => fresh seed _ s!"name/{i}")
  let salts := sliceOf (who.map fun i => fresh seed _ s!"salt/{i}/0")
  let k ← call (OpenCoordinator.new g (sliceOf ((who ++ (List.range' 1 n).filter (· ∉ who)).map party)))
  let (requests, k) ← step (k.offer g names)
  let (offers, handles) ← turn "offer" who (who.zip x) requests.val fun y b => call (y.2.offer b (fresh seed _ s!"handle/{y.1}/0"))
  let (requests, k) ← step (k.begin g (sliceOf handles) salts)
  let k ← refused "a second offer" (k.offer g names)
  let k ← refused "a second batch" (k.begin g (sliceOf handles) salts)
  let (kept, commits) ← turn "0/commit" who (who.zip (x.zip offers)) requests.val fun y b => do
    let o ← call (y.2.1.commit y.2.2 b (fresh seed _ s!"handle/{y.1}/1")); return (o.1, o.2.2)
  let (_, k) ← stale k 0 handles commits (·.committed g)
  let (requests, k) ← step (k.reveal g ctx msg (fresh seed _ "pick/0"))
  let reveal (y : OpenSigner × open.OpenCommitted) (b : Slice U8) := do call (y.1.reveal (← call (y.1.read_reveal y.2 b)) g.gid set ctx msg)
  let (sig, k) ← if host = 0 then do
      let (revealed, values) ← turn "0/reveal" who (x.zip kept) requests.val reveal
      let (requests, k) ← stale k 0 commits values (·.revealed g)
      let (_, signs) ← turn "0/sign" who (x.zip revealed) requests.val fun y b => return ((), ← call (y.1.sign y.2 b))
      stale k 0 values signs (·.signed g)
    else do
      let own := who.idxOf host
      let order (mine theirs : Text) := if own = 0 then [mine, theirs] else [theirs, mine]
      let [a, b] := (if own = 0 then id else List.reverse) (who.zip (x.zip (kept.zip (requests.val.zip commits)))) | throw "two signers"
      let (z, early) ← reveal (a.2.1, a.2.2.1) a.2.2.2.1.deref
      let k ← refused "a stored reply" (k.request_pair g (party host) a.2.2.2.2.deref)
      let (request, k) ← step (k.request_pair g (party host) early.deref)
      note "0/both/request" [b.1] [request]
      let reply ← call (b.2.1.reveal_and_sign (← call (b.2.1.read_pair b.2.2.1 request.deref)) g.gid set ctx msg)
      note "0/both/value" [b.1] [reply]
      let (requests, k) ← stale k (1 - own) commits (order none reply) (·.revealed g)
      let some r := requests.val[own]? | throw "no request"
      stale k own (order early none) (order (← call (a.2.1.sign z r.deref)) none) (·.signed g)
  if ← got k.is_open then throw "the batch stays open"
  sig.elim (throw "no signature") pure
end

def plain (b : ByteArray) : Common.Bytes := b.toList.map fun x => .ofNat 256 x.toNat
/-- The streams of the test's own Keccak, which is faster than the specification's and is compared with it at some places. -/
def stream (f : RimeKem.Bytes → Nat → RimeKem.Bytes) (y : Common.Bytes) (i : Nat) : Fin 256 :=
  .ofNat 256 (f (y.toArray.map (·.val.toUInt8)) (i + 1))[i]!.toNat
def xof : Fips204.Xof := ⟨stream RimeKem.shake256, stream RimeKem.shake128⟩
def agrees (y : Common.Bytes) : Bool := [0, 135, 136, 167, 168, 400].all fun i => xof.H y i = Fips204.real.H y i ∧ xof.G y i = Fips204.real.G y i
/-- The first place at which the run departs from the line, if there is one. -/
def departs (c : Json) (change : Bool) : Except String Unit := do
  let number (k : String) := (c.getObjValAs? Nat k).toOption.getD 0
  let text (k : String) := unhex <$> c.getObjValAs? String k
  let seed ← text "seed"; let ctx ← text "ctx"; let msg ← text "msg"
  let msg := if change then msg.set! 0 (msg[0]! ^^^ 1) else msg
  let who ← c.getObjValAs? (List Nat) "signers"
  let ((pk, sig), log) ← StateT.run (s := #[]) do
    let (d, data) ← makeKey seed (number "suite") (number "t") (number "n")
    let g ← call (group.group d.deref data.deref)
    let sig ← if number "suite" = 9 then do
        let x ← who.mapM fun i => call (open_link.OpenSigner.recover (fresh seed _ s!"identity/{i}") d.deref data.deref)
        signOpen seed g who (slice ctx) (slice msg) (number "n") (number "host") x
      else do
        let x ← who.mapM fun i => call (session.Signer.recover (fresh seed _ s!"identity/{i}") d.deref data.deref)
        sign seed g who x (slice ctx) (slice msg) (number "local") (number "host") (number "suite" = 2)
    return (ofSlice (← got (group.Group.public_key g)), ofVec sig)
  let steps ← c.getObjValAs? (Array (String × Nat × String)) "steps" <|> do
    (← c.getObjValAs? (Array (Array Json)) "steps").mapM fun a => return (← a[0]!.getStr?, ← a[1]!.getNat?, ← a[2]!.getStr?)
  for (want, have') in steps.zip log do
    if want ≠ (have'.1, (ofVec have'.2).size, digest (ofVec have'.2)) then throw s!"differs at {want.1}"
  if steps.size ≠ log.size ∨ digest pk ≠ (← c.getObjValAs? String "pk") ∨ digest sig ≠ (← c.getObjValAs? String "sig") then throw "differs at the end"
  if !agrees ((plain sig).take 300) ∨ Fips204.verify Fips204.ml65 xof Refine.Mldsa.used (plain pk) (plain msg) (plain sig) (plain ctx) ≠ some (some true) then
    throw "Verify refuses"
def main (args : List String) : IO UInt32 := do
  let lines ← IO.FS.lines (args.headD "")
  let change := (← IO.getEnv "CHANGE").isSome
  let mut bad := 0
  for k in args.tail.map String.toNat! do
    let start ← IO.monoMsNow
    let r ← IO.lazyPure fun _ => Json.parse lines[k - 1]! >>= (departs · change)
    IO.println s!"line {k}: {match r with | .ok _ => "equal, and Verify accepts" | .error e => e} ({((← IO.monoMsNow) - start) / 1000} s)"
    if r.isOk = change then bad := bad + 1
  return if bad = 0 ∧ args.length > 1 then 0 else 1
