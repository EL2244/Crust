import Verified
import RimeKem
import Rust.Nunatak.Funs
import Refine.Nunatak.Statement.Bodies
/-! NunatakRun PART FILE [CONTROL]: plays a vector file of the crate nunatak on the translated code, as tests/vectors.rs does,
with the translated hashes and ML-DSA. ML-KEM comes from RimeKem.lean, and so does SHAKE256 for the seeds and the meter. The part sign
plays nunatak.txt (the import of a stock key, batches and all signatures), and first ends after its first signature. The part
keys plays keygen.txt, and keygen then also signs under the generated key in other roles, for which there is no vector.
FIPS 204's Verify in Lean must accept each signature, and refuse it on another message. A control is "seed PURPOSE", which flips
a bit of these seeds, or "hop PHASE STEP BACK PLACE", which flips a bit of that byte in the messages at that place of the meter. -/
open Aeneas Aeneas.Std Replay nunatak

deriving instance Inhabited for nunatak.Ext
/-- The outside calls of the tie's theorems on the crate's own hashes. -/
instance : nunatak.Ext := Refine.Nunatak.made { (default : nunatak.Ext) with
  ext_EK_LEN := .ok 1568#usize
  ext_CT_LEN := .ok 1568#usize
  ext_public_key s := .ok (vec ⟨RimeKem.publicKey (ofArray s).data⟩)
  ext_encapsulate k m := .ok (if RimeKem.valid (ofSlice k).data then
    let x := RimeKem.encaps (ofSlice k).data (ofArray m).data; some (vec ⟨x.1⟩, ⟨array _ ⟨x.2⟩⟩) else none)
  ext_decapsulate s c := .ok (if c.length = 1568 then some ⟨array _ ⟨RimeKem.decaps (ofArray s).data (ofSlice c).data⟩⟩ else none) }

/-! ## The seeds and the meter of the crate harness -/
structure Net where (label : String) (phase step count : Nat := 0) (seen : ByteArray := .empty) (skipped : Bool := false)
abbrev M := StateT Net Play
def le (size n : Nat) : ByteArray := ⟨((List.range size).map fun i => (n / 256 ^ i % 256).toUInt8).toArray⟩
def digest (b : ByteArray) : ByteArray := ⟨RimeKem.shake256 b.data 32⟩
def turned (b : ByteArray) (i : Nat) : ByteArray := b.set! i (b[i]! ^^^ 1)
def seed (purpose : String) (party : Nat) (count : Nat := 0) : M (Std.Array U8 32#usize) := do
  let b := digest ("harness/seed".toUTF8 ++ le 8 count ++ s!"{(← get).label}/{purpose}/{party}".toUTF8)
  return array _ (if (← getThe Cursor).flip = s!"seed {purpose}" then turned b 0 else b)
def begin (phase : Nat) : M Unit := modify ({ · with phase, step := 0 })
def next : M Unit := modify fun n => { n with step := n.step + 1 }
/-- Whether a reply releases one attempt and skips another. -/
def skips (y : ByteArray) : Bool := y.size = 5 + 9 + 7004 + 9 + 32 ∧ y[5]! = 4 ∧ y[5 + 9 + 7004]! = 6
/-- One message to a party, or back from it if back is 1. -/
def carry (back party : Nat) (y : alloc.vec.Vec U8) : M (alloc.vec.Vec U8) := do
  let n ← get
  let y := match (← getThe Cursor).flip.splitOn " " with
    | ["hop", p, s, b, i] => if [p, s, b] = [n.phase, n.step, back].map toString then turned (ofVec y) i.toNat! else ofVec y
    | _ => ofVec y
  modify fun n => { n with seen := n.seen ++ le 1 n.phase ++ le 1 back ++ le 8 n.step ++ le 8 party ++ le 8 y.size ++ y
                           skipped := n.skipped ∨ n.phase = 2 ∧ back = 1 ∧ skips y }
  return vec y
def transcript (label : String) : M Unit := do
  expect label (digest (← get).seen); modify ({ · with seen := .empty })
def taken {α} (what : String) : core.result.Result α Abort → M α
  | .Ok a => pure a
  | .Err e => throw s!"{what} gives {match e with
    | .Malformed => "Malformed" | .Order => "Order" | .Mac => "Mac" | .Tag => "Tag"
    | .Proof => "Proof" | .Used => "Used" | .Verify => "Verify" | .Key => "Key"}"
def sure {α} (what : String) (r : Result (core.result.Result α Abort)) : M α := do taken what (← call r)
def step {α σ} (what : String) (r : Result (core.result.Result α Abort × σ)) : M (α × σ) := do
  let (a, s) ← call r; return (← taken what a, s)
/-- One round with one party. -/
def turn {σ} (party : Usize) (y : alloc.vec.Vec U8) (f : Slice U8 → M (alloc.vec.Vec U8 × σ)) : M (Slice U8 × σ) := do
  let (reply, s) ← f (← carry 0 party.val y).deref
  let reply ← carry 1 party.val reply
  next
  return (reply.deref, s)

/-! ## The rounds of tests/common -/
/-- The seeds link, which serve as identity keys. -/
def links : M (Std.Array (alloc.vec.Vec U8) 3#usize) := do
  let key (i : Nat) : M (alloc.vec.Vec U8) := do return vec (ofArray (← seed "link" i))
  return Array.make 3#usize [← key 0, ← key 1, ← key 2]
/-- Rounds 0 and 1 are calls of Listed, and round 2 is checked on the two others' replies, joined. -/
def drive (job : keygen.Job) (steps : Nat) (states : List keygen.Listed) : M (List keygen.Share) := do
  let all (back : Nat) (l : List (alloc.vec.Vec U8)) := l.zipIdx.mapM fun (y, i) => carry back i y
  let mut inputs := List.replicate 3 (vec .empty)
  let mut states : List (keygen.Keygen ⊕ keygen.Bound ⊕ keygen.Listed) := states.map (.inr ∘ .inr)
  begin 0
  for k in [:steps] do
    let moves ← (states.zip (← all 0 inputs)).zipIdx.mapM fun ((s, y), i) => match s with
      | .inl s => (fun r => (.inl r.1, r.2)) <$> sure s!"round {k}" (s.round y.deref)
      | .inr (.inr s) => if k = 1 then (fun r => (.inr (.inl r.1), r.2)) <$> sure "bind" (s.bind y.deref)
        else (fun r => (.inr (.inr r.1), r.2)) <$> sure s!"round {k}" (s.round y.deref)
      | .inr (.inl s) =>
        let (y, n) := (ofVec y, if i = 0 then 85 + 1568 else 85)
        (fun r => (.inl r.1, r.2)) <$> sure "checked" (s.checked (slice (y.extract 0 n)) (slice (y.extract n y.size)))
    let replies ← all 1 (moves.map (·.2))
    let others (j : Nat) := vec ((replies.eraseIdx j).foldl (· ++ ofVec ·) .empty)
    inputs ← if k = 1 then pure ([0, 1, 2].map others) else (·.val) <$> sure "relay" (keygen.relay job (usize k) (sliceOf replies))
    states := moves.map (·.1)
    next
  (states.zip (← all 0 inputs)).mapM fun (s, y) => do sure "finish" ((← given "state" s.getLeft?).finish y.deref)
def usual : Roles := ⟨2#usize, 0#usize, 1#usize⟩
def generated : M (List keygen.Share) := do
  drive (.Generate usual) 9 (← [0, 1, 2].mapM fun i => do
    given "new" (← call (keygen.Listed.new (usize i) usual (← links) (← seed "keygen" i) (← seed "identity" i) 0#u64)))
def imported : M (List keygen.Share) := do
  let zeros (n : Nat) := slice ⟨.replicate n 0⟩
  let (true, pk, sk) ← call (mldsa.sign.keygen .MlDsa65 (← seed "key" 0) (zeros 1952) (zeros 4032)) | throw "no key"
  let dealt ← sure "split" (keygen.split sk (← seed "split" 0) (← links))
  let shares ← drive .Import 4 (← dealt.val.zipIdx.mapM fun (y, i) => do
    sure "import" (keygen.Listed.import (usize i) y.val.deref (← links) (← seed "import" i) (← seed "identity" i) 0#u64))
  unless shares.all fun s => (ofVec s.pk).data = (ofSlice pk).data do throw "another key"
  return shares

structure World where (roles : Roles) (dealer first second : party.Party)
def world (roles : Roles) (shares : List keygen.Share) : M World := do
  let one (i : Usize) : M party.Party := do given "from_share" (← call (party.Party.from_share (← given "share" shares[i.val]?)))
  return ⟨roles, ← one roles.dealer, ← one roles.first, ← one roles.second⟩
def batch (w : World) : M World := do
  let ⟨r, dealer, first, second⟩ := w
  let k ← modifyGet fun n => (n.count + 1, { n with count := n.count + 1 })
  begin 1
  let (y, first) ← step "begin" (first.begin (← call (first.plan r 4#usize)) (← seed "n1" r.first.val k) (word k))
  let (y, second) ← turn r.second y fun y => do step "join" (second.join r y (← seed "n2" r.second.val k) (word k))
  let (y, first) ← step "ask" (first.ask y)
  let (y, _) ← turn r.dealer y fun y => return (← sure "deal" (dealer.deal r y), ())
  let mut (y, first) ← step "dealt" (first.dealt y)
  let mut second := second
  for _ in [:64] do
    unless ← call first.awaits_reply do
      return ⟨r, dealer, first, (← step "exchange" (second.exchange (← carry 0 r.second.val y).deref)).2⟩
    let (reply, after) ← turn r.second y fun y => do
      let (reply, after) ← step "exchange" (second.exchange y); return (← given "exchange" reply, after)
    second := after
    let (more, after) ← step "exchange" (first.exchange reply)
    first := after
    let some more := more | return ⟨r, dealer, first, second⟩
    y := more
  throw "no end of the batch"
def sign (w : World) (ctx msg : ByteArray) (width : Nat) : M (World × ByteArray) := do
  let mut approval ← sure "approve" (w.second.approve w.roles (slice ctx) (slice msg))
  let mut w := w
  for _ in [:64] do
    if (← call (w.first.ready w.roles)).val < width then w ← batch w
    begin 2
    let ⟨r, dealer, first, second⟩ := w
    let mut (out, first) ← call (first.sign r (slice ctx) (slice msg) (usize width))
    let mut second := second
    for _ in [:1000] do
      if let .Err .Used := out then break
      let (reply, after, left) ← turn r.second (← taken "signing" out) fun y => step "cosign" (second.cosign approval y)
      (second, approval) := (after, left)
      let (result, after) ← call (party.Party.impl.signing first reply)
      first := after
      match result with
      | .Ok (.Send y) => out := .Ok y
      | .Err e => out := .Err e
      | .Ok (.Signature sig) =>
        verified (ofVec first.pk) ctx msg (ofVec sig)
        return (⟨r, dealer, first, second⟩, ofVec sig)
    w ← batch ⟨r, dealer, first, second⟩
  throw "no signature"

/-! ## The two files -/
def words4 (v : alloc.vec.Vec U32) : ByteArray := v.val.foldl (fun b x => b ++ le 4 x.val) .empty
def shareBytes (s : keygen.Share) : ByteArray :=
  let join (l : List ByteArray) := l.foldl (· ++ ·) .empty
  le 1 s.party.val ++ join (s.keys.val.map ofArray) ++ join ((s.s1.val.zip s.s2.val).map fun x => words4 x.1 ++ words4 x.2) ++
    ofVec s.pk ++ words4 s.t0 ++ join (s.salts.val.map ofArray) ++ ofArray s.seal
def signs (whole : Bool) : M Unit := do
  let w ← world usual (← imported)
  modify ({ · with seen := .empty })
  expect "pk" (ofVec w.first.pk)
  let piece ← call (pieces.NoncePiece.expand (← seed "pair" 0) (.repeat _ 0#u8) 0#u32)
  expect "nonce 0 of piece 0 in a zero batch" (digest (words4 (← call piece.xi)))
  let mut (w, sig) ← sign w "context".toUTF8 "message".toUTF8 1
  transcript "transcript"
  expect "signature" sig
  unless whole do return
  for k in [:200] do
    (w, sig) ← sign w "context".toUTF8 s!"opened {k}".toUTF8 2
    if (← get).skipped then
      expect "messages signed two attempts at a time" (le 4 (k + 1))
      break
  transcript "transcript two attempts at a time"
  expect "last signature two attempts at a time" (digest sig)
def makes (whole : Bool) : M Unit := do
  let shown (what : String) (l : List keygen.Share) := l.zipIdx.forM fun (s, i) => expect s!"{what} share {i}" (digest (shareBytes s))
  let made ← generated
  transcript "generation transcript"
  expect "generation pk" (ofVec (← given "share" made.head?).pk)
  shown "generation" made
  let taken ← imported
  transcript "import transcript"
  shown "import" taken
  if whole then discard (sign (← world ⟨0#usize, 2#usize, 1#usize⟩ made) .empty "generated".toUTF8 1)

/-- The label of the seeds stands in quotes in the first line of the file. -/
def main : List String → IO UInt32
  | part :: file :: control => do
    let label := ((← IO.FS.readFile file).splitOn "\"").getD 1 ""
    let run := match part with
      | "sign" => signs true | "first" => signs false | "keygen" => makes true | "keys" => makes false | _ => throw "no such part"
    play (run.run' { label }) (file :: control)
  | _ => pure 2
