import Replay
import RimeKem
import Rust.Serac.Funs
/-! The translated crate serac, over those of nunatak-cores, seed-engine, moulin-core, clmul and mldsa, on
code/serac/vectors: dealt and generated keys, batches of kits, nonces and attempts, and signing, in both forms. The hash of all messages, the
kid, the shares and the signature must agree, and the translated ML-DSA verifier must accept. AES-256 is written here. Arguments: a
vector file, T, N and, as a control, the name of a seed whose first bit flips. -/
open Aeneas Aeneas.Std Replay serac
open seed_engine (Abort keys.Keys keys.Long keys.Terms)
open serac.party (Party Approval)
open serac.coordinator (Coordinator Want Turn)

/-! ## AES-256, on columns of four bytes with the first row in the low byte -/
namespace Aes
def double (x : UInt8) : UInt8 := (x <<< 1) ^^^ (if x >>> 7 = 1 then 0x1b else 0)
def box : ByteArray := Id.run do
  let mut t := ByteArray.mk (.replicate 256 0x63)
  let mut p : UInt8 := 1
  let mut q : UInt8 := 1
  for _ in [0:255] do
    p := p ^^^ double p
    q := q ^^^ (q <<< 1)
    q := q ^^^ (q <<< 2)
    q := q ^^^ (q <<< 4)
    if q >>> 7 = 1 then q := q ^^^ 0x09
    let turn (k : UInt8) := (q <<< k) ||| (q >>> (8 - k))
    t := t.set! p.toNat (q ^^^ turn 1 ^^^ turn 2 ^^^ turn 3 ^^^ turn 4 ^^^ 0x63)
  return t
def mixed : Array UInt32 := .ofFn (n := 256) fun i =>
  let s := box[i.val]!
  (double s).toUInt32 ||| s.toUInt32 <<< 8 ||| s.toUInt32 <<< 16 ||| (double s ^^^ s).toUInt32 <<< 24
@[inline] def turn (x k : UInt32) : UInt32 := (x <<< k) ||| (x >>> (32 - k))
@[inline] def row (x k : UInt32) : Nat := ((x >>> k) &&& 255).toNat
@[inline] def sub (a b c d : UInt32) : UInt32 :=
  box[row a 0]!.toUInt32 ||| box[row b 8]!.toUInt32 <<< 8 ||| box[row c 16]!.toUInt32 <<< 16 ||| box[row d 24]!.toUInt32 <<< 24
@[inline] def mix (a b c d : UInt32) : UInt32 :=
  mixed[row a 0]! ^^^ turn mixed[row b 8]! 8 ^^^ turn mixed[row c 16]! 16 ^^^ turn mixed[row d 24]! 24
def column (b : ByteArray) (i : Nat) : UInt32 :=
  b[i]!.toUInt32 ||| b[i + 1]!.toUInt32 <<< 8 ||| b[i + 2]!.toUInt32 <<< 16 ||| b[i + 3]!.toUInt32 <<< 24
def schedule (key : ByteArray) : Array UInt32 := Id.run do
  let mut w := Array.ofFn (n := 8) fun i => column key (4 * i.val)
  let mut r : UInt8 := 1
  for i in [8:60] do
    let mut x := w[i - 1]!
    if i % 8 = 0 then
      x := turn x 24
      x := sub x x x x ^^^ r.toUInt32
      r := double r
    else if i % 8 = 4 then x := sub x x x x
    w := w.push (w[i - 8]! ^^^ x)
  return w
/-- Appends the encryption of one block. -/
def encrypt (w : Array UInt32) (a b c d : UInt32) (out : Array U8) : Array U8 := Id.run do
  let mut (a, b, c, d) := (a ^^^ w[0]!, b ^^^ w[1]!, c ^^^ w[2]!, d ^^^ w[3]!)
  for r in [1:14] do
    (a, b, c, d) := (mix a b c d ^^^ w[4 * r]!, mix b c d a ^^^ w[4 * r + 1]!, mix c d a b ^^^ w[4 * r + 2]!, mix d a b c ^^^ w[4 * r + 3]!)
  let mut out := out
  for x in [sub a b c d ^^^ w[56]!, sub b c d a ^^^ w[57]!, sub c d a b ^^^ w[58]!, sub d a b c ^^^ w[59]!] do
    for k in [0, 8, 16, 24] do out := out.push (byte (x >>> k).toUInt8)
  return out
def blocks (key : List U8) (input : Slice (Std.Array U8 16#usize)) : Slice (Std.Array U8 16#usize) :=
  let w := schedule (bytes key)
  sliceOf (input.val.map fun x =>
    let b := ofArray x
    array _ (bytes (encrypt w (column b 0) (column b 4) (column b 8) (column b 12) #[]).toList))
/-- Counter mode, 64 blocks at a time. -/
def pour {S : Type} (take : S → Usize → Slice U8 → Result S) (key : List U8) (first count : Nat) (sink : S) : Except String S := do
  let w := schedule (bytes key)
  let mut sink := sink
  for i in [0:(count + 63) / 64] do
    let mut out := Array.mkEmpty 1024
    for j in [64 * i:min count (64 * i + 64)] do
      let n := (first + j).toUInt64
      out := encrypt w n.toUInt32 (n >>> 32).toUInt32 0 0 out
    sink ← run (take sink (usize (64 * i)) (sliceOf out.toList))
  return sink
end Aes

/-- ML-KEM comes from RimeKem.lean, and the hash calls of moulin-core run their translated bodies. -/
instance : Ext where
  ext_Cipher_new key := .ok ⟨key.val⟩
  ext_Cipher_encrypt c input _ := .ok (Aes.blocks c.key input)
  ext_Cipher_pour inst c first count sink := match Aes.pour inst.take c.key first.val count.val sink with
    | .ok s => .ok s
    | .error _ => .fail .panic
  ext_to_line _ := .ok 0#usize
  ext_kem_key s := .ok (vec ⟨RimeKem.publicKey (ofArray s).data⟩)
  ext_encapsulate k m := .ok (if RimeKem.valid (ofSlice k).data then
    let x := RimeKem.encaps (ofSlice k).data (ofArray m).data; some (vec ⟨x.1⟩, ⟨array _ ⟨x.2⟩⟩) else none)
  ext_decapsulate s c := .ok (if c.length = 1568 then some ⟨array _ ⟨RimeKem.decaps (ofArray s).data (ofSlice c).data⟩⟩ else none)
  hash := 0
  g := 0
  prf := 0
  shake256 := 0
  shake128 := 0

/-! ## Seeds and the hash of all messages, as in the crate harness -/
abbrev Vec := alloc.vec.Vec
def le (n width : Nat) : ByteArray := ⟨.ofFn (n := width) fun i => (n / 256 ^ i.val).toUInt8⟩
def squeezed (x : mldsa.keccak.Xof) (n : Nat) : Play ByteArray := do
  return ofSlice (← call (x.finish >>= (·.squeeze (slice ⟨.replicate n 0⟩)))).2
def digest (b : Slice U8) : Play ByteArray := do squeezed (← call (mldsa.keccak.Xof.shake256 >>= (·.absorb b))) 32
def seed (n : Usize) (purpose : String) (j counter : Nat) (label := "vectors") : Play (Std.Array U8 n) := do
  let input := "harness/seed".toUTF8 ++ le counter 8 ++ s!"{label}/{purpose}/{j}".toUTF8
  let b ← squeezed (← call (mldsa.keccak.Xof.shake256 >>= (·.absorb (slice input)))) n.val
  return array _ (if s!"{purpose} {j}" = (← get).flip then b.set! 0 (b[0]! ^^^ 1) else b)
structure Meter where
  hash : mldsa.keccak.Xof
  phase : Nat := 0
  step : Nat := 0
abbrev Run := StateT Meter Play
def begin (phase : Nat) : Run Unit := do
  (← IO.getStderr).putStrLn s!"{← IO.monoMsNow} phase {phase}"
  modify ({ · with phase, step := 0 })
def note (reply : Bool) (step j : Nat) (m : Slice U8) : Run Unit := do
  let s ← get
  let head := ⟨#[s.phase.toUInt8, reply.toUInt8]⟩ ++ le step 8 ++ le j 8 ++ le m.len.val 8
  set { s with hash := ← call (s.hash.absorb (slice head) >>= (·.absorb m)) }
/-- A delivery to the parties from number first on, and their replies if these are sent. -/
def round {σ α} (sent : α → Option (Vec U8)) (first : Nat) (states : List σ) (told : List (Vec U8)) (f : Nat → σ → Slice U8 → Play α) :
    Run (List α) := do
  let step := (← get).step
  modify ({ · with step := step + 1 })
  for (m, i) in told.zipIdx first do note false step i m.deref
  let done ← ((states.zip told).zipIdx first).mapM fun ((s, m), i) => f i s m.deref
  for (a, i) in done.zipIdx first do if let some m := sent a then note true step i m.deref
  return done
/-- A call that changes a state and must not refuse. -/
def turn {α σ} (what : String) (r : Result (core.result.Result α Abort × σ)) : Play (α × σ) := do
  let (a, s) ← call r
  return (← unwrap what a, s)

/-! ## Keys -/
def filled (b : UInt8) : Std.Array U8 64#usize := .repeat _ (byte b)
def process : Play seed_engine.sealed.Process := call (seed_engine.sealed.Process.new (filled 4))
/-- The holders' ML-KEM keys: those of the run in the sealed form, and those of all dealt set-ups in the plain one. -/
def kemsOf (p : profile.Profile) : Play (List (Vec U8)) := (List.range p.cores.n.val).mapM fun j => do
  call (seed_engine.setup.kem_key (← seed 64#usize "kem" j 0 (if p.sealed then "vectors" else "holders")))
def dealerKey : Vec U8 := vecOf (.replicate 32 (byte 5))
def setUp (p : profile.Profile) (long : keys.Long) : Play (List keys.Keys) := do
  let t : keys.Terms := ⟨p.cores.n, p.cores.f, ← given "holders" (← call (seed_engine.setup.holders (sliceOf (← kemsOf p)))), long, p.cores.slots⟩
  let .Dealt d ← call (seed_engine.keys.Origin.of dealerKey.deref) | throw "no dealer"
  return (← given "set-up" (← call (seed_engine.keys.deal t d (← seed _ "set-up" 0 0)))).val
/-- Sealed keys from their store, as value number n of a process. -/
def loaded (k : keys.Keys) (n : Nat) : Play keys.Keys := do
  let stored := (← call k.encode).val.deref
  let mut now ← turn "load" (seed_engine.sealed.load stored (← process))
  for _ in [0:n] do now ← turn "load" (seed_engine.sealed.load stored now.2)
  return now.1
/-- A sealed set-up on ML-KEM keys. -/
partial def setUpOnKem (p : profile.Profile) (long : keys.Long) : Run (List keys.Keys) := do
  let secret ← (List.range p.cores.n.val).mapM fun j => (seed 64#usize "kem" j 0 : Play _)
  let kems := sliceOf (← kemsOf p)
  let t : keys.Terms := ⟨p.cores.n, p.cores.f, ← given "holders" (← call (seed_engine.setup.holders kems)), long, p.cores.slots⟩
  let rec go (n : Nat) (moves : List (seed_engine.setup.Setup × Vec U8)) : Run (List keys.Keys) := do
    let replies ← must "relay" (seed_engine.setup.relay t (usize n) (sliceOf (moves.map (·.2))))
    if n = seed_engine.setup.ROUNDS.val then round (fun _ => none) 0 moves replies.val fun _ s b => do loaded (← must "finish" (s.1.finish b)) 0
    else go (n + 1) (← round (some ·.2) 0 moves replies.val fun _ s b => must "step" (s.1.step b))
  begin 0
  go 1 (← round (some ·.2) 0 secret (secret.map fun _ => vecOf []) fun j own _ => do
    (·.1) <$> turn "set-up" (seed_engine.setup.sealed.Setup.sealed t (usize j) kems own (← seed _ "lasting" j 0, ← process) (← seed _ "set-up" j 0)))
def fine {α} : core.result.Result α Abort → Option α | .Ok a => some a | .Err _ => none
def dealt (p : profile.Profile) (all : List keys.Keys) : Play (List key.Share) := do
  let first ← given "keys" all.head?
  let kems ← kemsOf p
  let mut made := none
  for number in [0:4] do
    if made.isNone then made := fine (← call (dealer.deal p first.terms (sliceOf kems) (first.«name», filled 9) (← seed _ "key" 0 number)))
  let strings ← given "deal" made
  ((strings.val.zip all).zipIdx).mapM fun ((s, k), j) => do
    must "take" (dealer.take ⟨p, vecOf kems, some dealerKey, filled 9⟩ (sliceOf []) k s.val.deref (← seed _ "own" j 0))
/-- One run of key generation, or none if a holder refuses. -/
partial def generate (p : profile.Profile) (all : List keys.Keys) (number : Nat) : Run (Option (List key.Share)) := do
  if number = 0 then begin 0
  let k ← given "keys" all.head?
  let kems := sliceOf (← kemsOf p)
  let rec go (host : keygen.Host) (moves : List (Option (keygen.Keygen × Vec U8))) : Run (Option (List key.Share)) := do
    let some moves := moves.mapM id | return none
    let (states, sent) := moves.unzip
    let (replies, host) ← turn "host" (host.round (sliceOf sent))
    if ← call (← given "holder" states.head?).waits_for_verdict then
      return (← round (fun _ => none) 0 (states.zip all) replies.val fun _ (s, k) b =>
        fine <$> call (if p.sealed then s.finish_sealed k (sliceOf []) b else s.finish b)).mapM id
    go host (← round (·.map (·.2)) 0 (states.zip all) replies.val fun _ (s, k) b => fine <$> call (s.step k b))
  go (← must "host" (keygen.Host.new p k.terms k.«name»)) (← round (·.map (·.2)) 0 all (all.map fun _ => vecOf []) fun j k _ => do
    let fresh := ofArray (← seed 96#usize "keygen" j number)
    -- The process of the set-up has given two numbers before the first run.
    if p.sealed then return fine (← call (keygen.Keygen.sealed p (← loaded k (number + 2), kems) (array _ (fresh.extract 0 64)))).1
    fine <$> call (keygen.Keygen.new p (k, some dealerKey.deref, kems) (array _ (fresh.extract 0 64)) (array _ (fresh.extract 64 96))))

/-! ## Batches and signing -/
structure World where
  parties : List Party
  co : Coordinator
  batches : Nat
def sizes : Want → Usize | .Attempts => 3#usize | .Nonces => 4#usize | .Kits => 8#usize
/-- A round of all holders. -/
def all (ps : List Party) (told : List (Vec U8)) (f : Nat → Party → Slice U8 → Play (Vec U8 × Party)) (reply := true) :
    Run (List (Vec U8) × List Party) :=
  List.unzip <$> round (fun a => if reply then some a.1 else none) 0 ps told f
partial def batch (first : Bool) (want : Want) (w : World) : Run World := do
  begin 1
  let ⟨ps, co, number⟩ := w
  let (asks, co) ← call co.ask
  let (salts, ps) ← all ps asks.val fun j p b => do turn "salt" (Party.impl.salt p (← seed _ "salt" j number) b)
  let (request, co) ← turn "request" (co.request want (sizes want) (sliceOf salts))
  let rec go (co : Coordinator) (sent : List (Vec U8)) (ps : List Party) : Run World := do
    let ((replies, last), co) ← turn "batch" (co.batch (sliceOf sent))
    if last then
      let deposits := first && !(want matches .Attempts)
      let (answers, ps) ← all ps replies.val (fun _ p b => turn "verdict" (p.verdict b)) deposits
      return ⟨ps, (← turn "passed" (co.passed (sliceOf answers))).2, number + 1⟩
    let (sent, ps) ← all ps replies.val fun _ p b => turn "step" (p.step b)
    go co sent ps
  let (sent, ps) ← all ps (asks.val.map fun _ => request) fun j p b => do turn "join" (p.join (← seed _ "noise" j (number + 1)) b)
  go co sent ps
partial def fill (first : Bool) (want : Want) (w : World) : Run World := do
  unless want matches .Attempts do return ← batch first want w
  let (next, co) ← call (w.co.lacks (sizes .Attempts) (sizes .Nonces))
  let w ← batch first next { w with co }
  if next matches .Attempts then return w else fill first want w
partial def sign (first : Bool) (helpers : Nat) (a : Approval) (next : Turn) (w : World) : Run (Vec U8) := match next with
  | .Signed sig => pure sig
  | .Empty want => do
    let w ← fill first want w
    begin 2
    let (next, co) ← turn "resume" w.co.resume
    sign first helpers a next { w with co }
  | .Send entries => do
    let ⟨ps, co, number⟩ := w
    let (rest, signers) := ps.splitAt helpers
    let (answers, signers) := (← round (some ·.1) helpers signers entries.val fun _ p b => turn "sign" (p.sign a b)).unzip
    let (next, co) ← turn "round" (co.round (sliceOf answers))
    sign first helpers a next ⟨rest ++ signers, co, number⟩

def transcript : Run ByteArray := do squeezed (← get).hash 32
def generated (p : profile.Profile) (all : List keys.Keys) : Run (List key.Share) := do
  let mut made := none
  for number in [0:4] do
    if made.isNone then made := ← generate p all number
  given "key" made
/-- The plain form signs on dealt keys, and the sealed one on generated keys. -/
def signature (t n f stages : Nat) (long : keys.Long) (sealed := false) : Run Unit := do
  let p := { ← given "row" (← call (profile.Profile.row (usize t) (usize n) (usize f) (usize stages))) with sealed }
  let all ← if sealed then setUpOnKem p long else setUp p long
  let terms := (← given "keys" all.head?).terms
  let signers : U32 := ⟨.ofNat _ ((2 ^ t - 1) * 2 ^ (n - t))⟩
  let shares ← if sealed then generated p all else dealt p all
  let parties ← (shares.zip all).mapM fun (s, k) => do call ((← must "new" (Party.new s k)).admit_signers (sliceOf [signers]))
  let group := (← given "holder" parties.head?).share.group
  let (ctx, message) := (slice "context".toUTF8, slice "message".toUTF8)
  let a ← given "approval" (← call (Approval.new group signers ctx message))
  begin 2
  let (next, co) ← turn "begin" ((← must "new" (Coordinator.new group terms signers)).begin ctx message)
  let sig ← sign (t = f + 1) (n - t) a next ⟨parties, co, 0⟩
  unless ← call (mldsa.verify.verify .MlDsa65 group.pk.deref ctx message sig.deref) do throw "Verify refused"
  expect s!"{t} of {n} kid" (ofArray group.kid)
  expect s!"{t} of {n} transcript" (← transcript)
  expect s!"{t} of {n} signature" (← digest sig.deref)
def keyPair (t n f : Nat) (long : keys.Long) : Run Unit := do
  let p ← given "row" (← call (profile.Profile.row (usize t) (usize n) (usize f) 2#usize))
  let all ← setUp p long
  let [x, y] := (← generated p all).take 2 | throw "no key"
  expect s!"{t} of {n} kid" (ofArray x.group.kid)
  expect s!"{t} of {n} transcript" (← transcript)
  expect s!"{t} of {n} generated share 1" (← digest (← call y.encode).val.deref)
  let z ← given "share" (← dealt p all)[1]?
  expect s!"{t} of {n} dealt share 1" (← digest (← call z.encode).val.deref)
  expect s!"{t} of {n} handed 1" (ofArray (← call (dealer.handed.handed z)).val)

def main (args : List String) : IO UInt32 := do
  let file :: t :: n :: flip := args | throw (.userError "FILE T N [SEED]")
  let sealed := file.endsWith "sealed.txt"
  let part : Run Unit := match file.endsWith "keys.txt", t, n with
    | false, "2", "3" => signature 2 3 1 1 .Aes sealed
    | false, "3", "4" => signature 3 4 1 2 .Aes sealed
    | false, "5", "5" => signature 5 5 2 3 .Keccak sealed
    | false, "7", "10" => signature 7 10 3 3 .Keccak
    | true, "2", "3" => keyPair 2 3 1 .Aes
    | true, "3", "5" => keyPair 3 5 2 .Keccak
    | true, "7", "10" => keyPair 7 10 3 .Aes
    | _, _, _ => throw "no such row"
  play (do part.run' ⟨← call mldsa.keccak.Xof.shake256, 0, 0⟩) (file :: flip)
