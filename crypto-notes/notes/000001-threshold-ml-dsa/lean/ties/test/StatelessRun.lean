import Verified
import RimeKem
import Rust.NunatakStateless.Funs
import Refine.Stateless.Statement.Bodies
/-! StatelessRun PART FILE [CONTROL]: plays the vector file of the crate nunatak-stateless on the translated code, as
tests/vectors.rs does, with the translated oracles, hashes and ML-DSA. The seeds and the digests of the meter take SHAKE256 from
RimeKem.lean. The part sign plays the file. The part again then signs the same message on the other plan, under another order of
triples, with names on the pair keys and with each cache lost before each request, and computes the signature in the clear, for which there are no vectors: both
must give the file's signature. FIPS 204's Verify in Lean must accept each signature, and refuse it on another message. A control is
"seed PURPOSE", which flips a bit of that seed, "hop STEP BACK PLACE", which flips a bit of that byte in the messages at that
place of the meter, or "approved", under which the parties approve another message than the coordinator's. -/
open Aeneas Aeneas.Std Replay nunatak_stateless

deriving instance Inhabited for nunatak.Ext
/-- The outside calls of the tie's theorems on the crate's own oracles. No call reaches ML-KEM. -/
instance : nunatak_stateless.Ext := Refine.Stateless.made default

/-! ## The seeds and the meter of the crate harness -/
structure Net where (label : String) (step : Nat := 0) (seen : ByteArray := .empty)
abbrev M := StateT Net Play
def le (size n : Nat) : ByteArray := ⟨((List.range size).map fun i => (n / 256 ^ i % 256).toUInt8).toArray⟩
def digest (b : ByteArray) : ByteArray := ⟨RimeKem.shake256 b.data 32⟩
def turned (b : ByteArray) (i : Nat) : ByteArray := if i < b.size then b.set! i (b[i]! ^^^ 1) else b
def seed (purpose : String) : M (Std.Array U8 32#usize) := do
  let b := digest ("harness/seed".toUTF8 ++ le 8 0 ++ s!"{(← get).label}/{purpose}/0".toUTF8)
  return array _ (if (← getThe Cursor).flip = s!"seed {purpose}" then turned b 0 else b)
/-- One message to a party, or back from it if back is 1. -/
def carry (back party : Nat) (y : alloc.vec.Vec U8) : M (alloc.vec.Vec U8) := do
  let n ← get
  let y := match (← getThe Cursor).flip.splitOn " " with
    | ["hop", s, b, i] => if [s, b] = [n.step, back].map toString then turned (ofVec y) i.toNat! else ofVec y
    | _ => ofVec y
  modify fun n => { n with seen := n.seen ++ le 1 2 ++ le 1 back ++ le 8 n.step ++ le 8 party ++ le 8 y.size ++ y }
  return vec y
def named : Abort → String
  | .Malformed => "Malformed" | .Order => "Order" | .Link => "Link" | .Fact => "Fact" | .Proof => "Proof" | .Tag => "Tag"
  | .Claim => "Claim" | .Verify => "Verify" | .Cache => "Cache" | .Key => "Key" | .Unapproved => "Unapproved"
def sure {α} (what : String) (r : Result (core.result.Result α Abort)) : M α := do
  match ← call r with | .Ok a => pure a | .Err e => throw s!"{what} gives {named e}"

/-! ## The rounds of tests/common -/
/-- One signing of message under ctx, on a plan with one nonce and two attempts a session, in at most two passes over the
triples. The kinds of refusal are printed. -/
def sign (pk : ByteArray) (parties : List party.Party) (ctx message : ByteArray) (plan : U8) (order : List (List Nat)) (lose : Bool) :
    M ByteArray := do
  let approved := slice (if (← getThe Cursor).flip = "approved" then message.push 0 else message)
  let triples := order.map fun t => Array.make 3#usize [usize t[0]!, usize t[1]!, usize t[2]!]
  let kd := (← given "party" parties.head?).keys.kd
  let mut c ← sure "new" (coordinator.Coordinator.new (slice pk) kd (slice ctx) (slice message) (← seed "stamps") plan
    1#usize 0#usize 2#usize (vecOf triples))
  c ← call (c.with_passes 2#usize)
  let mut parties := parties.toArray
  let mut last := Array.replicate 4 (vec .empty)
  let mut kinds : List String := []
  modify ({ · with step := 0 })
  for _ in [:20000] do
    let (requests, after) ← call c.requests
    c := after
    if requests.val.isEmpty then
      let waits ← call c.open
      let .Going ← call (coordinator.Coordinator.impl.status c) | break
      if waits.val.isEmpty then break
      for p in waits.val do c := (← call (c.take p (← given "request" last[p.val]?).deref (.Err .Link))).2
      continue
    let arrived ← requests.val.mapM fun (p, y) => (p, ·) <$> carry 0 p.val y
    let mut answers : List (core.result.Result (alloc.vec.Vec U8) Abort) := []
    for (p, y) in arrived do
      let held ← given "party" parties[p.val]?
      let held ← if lose then call held.forget else pure held
      let (r, x) ← call (held.answer y.deref (slice ctx) approved)
      parties := parties.setIfInBounds p.val x
      answers := answers ++ [r]
    for ((p, y), r) in requests.val.zip answers do
      last := last.setIfInBounds p.val y
      let r : core.result.Result (alloc.vec.Vec U8) Abort ← match r with
        | .Ok reply => .Ok <$> carry 1 p.val reply
        | .Err e => pure (.Err e)
      if let .Err e := r then kinds := kinds.insert (named e)
      c := (← call (c.take p y.deref r)).2
    modify fun n => { n with step := n.step + 1 }
  IO.println s!"Refusals {kinds.reverse}"
  let .Signed sig ← call (coordinator.Coordinator.impl.status c) | throw "no signature"
  verified pk ctx message (ofVec sig)
  return ofVec sig

/-! ## The file -/
def signs (again : Bool) : M Unit := do
  let (pk, stored) ← sure "generate" (keys.generate (← seed "key"))
  let parties ← stored.val.mapM fun y => sure "decode" (party.Party.decode y.val.deref)
  expect "pk" (ofVec pk)
  expect "key digest" (ofArray (← given "party" parties.head?).keys.kd)
  let piece ← call (pieces.Nonce.expand (← seed "piece") (.repeat _ 0#u8) (.repeat _ 0#u8) 0#u32)
  expect "nonce 0 of a zero seed digest and message, Y" (digest (piece.y.val.foldl (fun b x => b ++ le 4 x.val) .empty))
  expect "dithers of that nonce, first 16" ((ofVec piece.dither).extract 0 16)
  let (ctx, message) := ("context".toUTF8, "message".toUTF8)
  let sig ← sign (ofVec pk) parties ctx message 1#u8 [[0, 1, 2], [3, 0, 1], [2, 3, 0], [1, 2, 3]] false
  expect "transcript" (digest (← get).seen)
  expect "signature" sig
  unless again do return
  let renamed ← parties.mapM fun x => do
    let nameOf (l : Nat) : Std.Array U8 64#usize :=
      array _ ⟨Array.replicate 64 (if l = x.keys.me.val then 0 else (2 ^ l + 2 ^ x.keys.me.val).toUInt8)⟩
    let k : keys.Keys := { x.keys with names := Array.make 4#usize [nameOf 0, nameOf 1, nameOf 2, nameOf 3] }
    sure "decode" (party.Party.decode (← call k.encode).val.deref)
  let other ← sign (ofVec pk) renamed ctx message 0#u8 [[3, 2, 1], [0, 3, 2], [1, 0, 3], [2, 1, 0]] true
  unless other.data = sig.data do throw "another signature on the other plan"
  let [a, b, c, d] := parties.map (·.keys) | throw "not four parties"
  let m ← given "formatted" (← call (link.formatted (slice ctx) (slice message)))
  let (clear, _) ← given "sign_in_clear" (← call (reference.sign_in_clear (Array.make 4#usize [a, b, c, d]) m.deref))
  unless (ofVec clear).data = sig.data do throw "another signature in the clear"

/-- The label of the seeds stands in quotes in the first line of the file. -/
def main : List String → IO UInt32
  | part :: file :: control => do
    let label := ((← IO.FS.readFile file).splitOn "\"").getD 1 ""
    let run := match part with | "sign" => signs false | "again" => signs true | _ => throw "no such part"
    play (run.run' { label }) (file :: control)
  | _ => pure 2
