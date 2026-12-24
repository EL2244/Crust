import Replay
import RimeKem
import Rust.MldsaListed.Funs
import Rust.PingoBound.Funs
/-! PingoRun FILE [PURPOSE PARTY]: the translated signers of the crate pingo on the first run of runs.txt, bound.txt or late.txt in
code/glaze/shared/vectors (5 of 5, three active): key generation, load, keys, a pool on the engine and blocks to a signature. FORM is 1, 2 or 3.
The coordinator is not translated, so FILE holds its requests, as code/glaze/shared/reference/runs.py forms them, and the three digests of all
messages from the vectors. The replies come from the translation, and each digest must agree. The stand-ins are the test's own ML-KEM, the
translated ML-DSA-87, a propose that leaves each value to the integer program, and the model's integer program for the matrix. The controls flip the
first bit of the seeds of one purpose and party, or of did or kid in the approval of one party. -/
open Aeneas Aeneas.Std Replay pingo
abbrev Vec := Aeneas.Std.alloc.vec.Vec

/-- Vectors.matrix of the model, on arrays. -/
def matrix (v : Array Int) : List I32 := Id.run do
  let start (t : Nat) := t * (515 - t) / 2
  let w := v.map fun x => (x + 4) / 8
  let squares := (Array.range 257).map fun t => (List.range (257 - t)).foldl (fun s i => s + w[start t + i]! ^ 2) (0 : Int)
  let mut out : Array Int := .replicate (257 * 257) 0
  for j in [0:257] do
    let mut col : Array Int := (Array.replicate 257 0).set! j (if 0 ≤ v[start j]! then -2 ^ 40 else 2 ^ 40)
    for s in [0:j + 1] do
      let t := j - s
      let mut dot : Int := 0
      for i in [t:257] do dot := dot + w[start t + i - t]! * col[i]!
      let alpha := (2 ^ 21 * dot).tdiv squares[t]!
      for i in [t:257] do col := col.modify i fun y => y - (alpha * w[start t + i - t]! + 524288) >>> 20
    for i in [0:257] do out := out.set! (257 * i + j) ((col[i]! + 32768) >>> 16)
  return out.toList.map fun x => ⟨.ofNat _ (x % 2 ^ 32).toNat⟩
def zeros (n : Nat) : Slice U8 := sliceOf (.replicate n (byte 0))
def pairOf (seed : Std.Array U8 32#usize) := mldsa.sign.keygen .MlDsa87 seed (zeros 2592) (zeros 4896)

/-- Calls of the crate glaze that this crate does not reach stop the run. -/
instance schemes : pingo.Keys where
  latent_rotation_propose _ _ := .ok (0#i64, 0#i64, true)
  latent_Twist_matrix w := .ok (vecOf (matrix (w.rotation.vectors.val.map (·.val)).toArray))
  kem_public d := .ok (vec ⟨RimeKem.publicKey (ofArray d).data⟩)
  kem_valid k := .ok (RimeKem.valid (ofSlice k).data)
  encaps k m := let x := RimeKem.encaps (ofSlice k).data (ofArray m).data
    .ok (if RimeKem.valid (ofSlice k).data then some (vec ⟨x.1⟩, ⟨array _ ⟨x.2⟩⟩) else none)
  decaps d c := .ok (if c.length = 1568 then some ⟨array _ ⟨RimeKem.decaps (ofArray d).data (ofSlice c).data⟩⟩ else none)
  identity seed := do let (made, pk, _) ← pairOf seed; .ok (if made then ⟨pk⟩ else vecOf [])
  sign seed ctx msg rnd := do
    let (made, _, sk) ← pairOf seed
    let (signed, sig) ← mldsa.sign.sign .MlDsa87 sk ctx msg rnd (zeros 4627)
    .ok (if made && signed then some ⟨sig⟩ else none)
  verify vk ctx msg sig := do
    let filled ← mldsa.listed.filled .MlDsa87 vk
    if filled then mldsa.verify.verify .MlDsa87 vk ctx msg sig else .ok false
  proof_block_commit _ _ _ _ := .fail .panic
  proof_leaf _ _ _ _ := .fail .panic
  proof_prove _ _ _ _ _ _ := .fail .panic

/-! ## Seeds, digests and the transcript of the harness -/
def le8 (n : Nat) : ByteArray := ⟨Array.ofFn (n := 8) fun i => (n / 256 ^ i.val % 256).toUInt8⟩
def seed (n : Usize) (purpose : String) (party counter : Nat) : Play (Std.Array U8 n) := do
  let b := RimeKem.shake256 ("harness/seed".toUTF8 ++ le8 counter ++ s!"vectors/{purpose}/{party}".toUTF8).data n.val
  return array n ⟨if (← get).flip = s!"{purpose} {party}" then b.set! 0 (b[0]! ^^^ 1) else b⟩
def digest (b : ByteArray) : Play ByteArray := ofArray <$> call (mldsa.keccak.Xof.shake256 >>= (·.with (slice b)) >>= (·.digest32))
def took {α σ} (what : String) (r : Result (core.result.Result α Abort × σ)) : Play (σ × α) := do
  let (a, s) ← call r
  return (s, ← unwrap what a)
def flipped (what : String) (i : Nat) (x : Std.Array U8 64#usize) : Play (Std.Array U8 64#usize) := do
  let b := ofArray x
  return if (← get).flip = s!"{what} {i}" then array _ (b.set! 0 (b[0]! ^^^ 1)) else x

/-- What a party holds, in the plain form or a bound one. A pool counts its steps from Roots on. -/
inductive Held
  | seed | run (g : keygen.KeyGen) | run' (g : keygen.bound.KeyGen) | disk (stored : Vec U8)
  | key (k : key.Key) | key' (k : key.bound.Key) | pool (k : key.Key) (p : session.Pool) (n : Nat) | pool' (k : key.Key) (p : session.bound.Pool) (n : Nat)
instance : Inhabited Held := ⟨.seed⟩
def everyone : Slice Usize := sliceOf ((List.range 5).map usize)
def layout : engine.Layout := ⟨6#usize, 5#usize⟩
def none' : Vec U8 := vecOf []
def approval (k : key.Key) (i : Nat) : Play session.Approval := do
  return ⟨← flipped "did" i k.group.val.did, ← flipped "kid" i k.group.val.kid, ⟨everyone⟩, usize i, vec "vectors".toUTF8, vec "a message".toUTF8⟩

/-- The call of party i at this phase and step. -/
def act (form : Nat) (desc : Slice U8) (phase step i : Nat) (h : Held) (m : Slice U8) : Play (Held × Vec U8) := do
  let build : Std.Array U8 32#usize := .repeat _ (byte i.toUInt8)
  let b := (ofSlice m)[0]!.toNat
  match h with
  | .seed =>
    let (own, did, fresh) := (← seed _ "party" i 0, ← call (keygen.digest desc), ← seed _ "run" i 0)
    if form = 1 then (fun y => (.run y.1, y.2)) <$> must "start" (keygen.KeyGen.start own did (usize i) desc fresh)
    else (fun y => (.run' y.1, y.2)) <$> must "start" (keygen.bound.KeyGen.start own did (usize i) desc build fresh)
  | .run g => match ← must "reply" (keygen.KeyGen.reply g m) with
    | .Send g out => pure (.run g, out)
    | .Certify _ stored out => pure (.disk stored.val, out)
  | .run' g => match ← must "reply" (keygen.bound.KeyGen.reply g m) with
    | .Send g out => pure (.run' g, out)
    | .Certify _ stored out => pure (.disk stored.val, out)
  | .disk stored =>
    let (_, kid, _) ← must "named" (keygen.named stored.deref)
    if form = 1 then pure (.key (← must "key" ((← must "load" (keygen.load desc (kid, usize i) stored.deref m)).key everyone)), none')
    else pure (.key' (← must "key" ((← must "load" (keygen.bound.load desc (kid, usize i) stored.deref m build)).key everyone)), none')
  | .key k => (fun y => (.pool k y.1 0, y.2)) <$> must "name" (session.Pool.name ⟨k⟩ m layout (← seed _ "name" i 0))
  | .key' k => (fun y => (.pool' k.inner.val y.1 0, y.2)) <$> must "name" (session.bound.Pool.name k m layout (← seed _ "name" i 0))
  | .pool k p n =>
    let next (n : Nat) (y : session.Pool × Vec U8) := (Held.pool k y.1 n, y.2)
    if n = 0 then
      if step = 1 then next 0 <$> took "start" (p.start m)
      else if ← call p.roots_due then next 1 <$> took "roots" (p.roots m (← seed _ "roots" i 0)) else next 0 <$> took "coins" (p.coins m)
    else if n = 1 then next 2 <$> took "toss" (p.toss m)
    else if n = 2 then pure (.pool k (← took "ready" (p.ready m)).1 3, none')
    else if phase = 1 then next n <$> took "commit" (p.commit m (← seed _ "commit" i b))
    else if step = 0 then next n <$> took "reveal" (p.reveal_for m (← approval k i))
    else if step = 1 then next n <$> took "score" (p.score m (← seed _ "score" i b))
    else if step = 2 then next n <$> took "prove" (p.prove m) else next n <$> took "answer" (p.answer m)
  | .pool' k p n =>
    let next (n : Nat) (y : session.bound.Pool × Vec U8) := (Held.pool' k y.1 n, y.2)
    if n = 0 then
      if step = 1 then next 0 <$> took "start" (p.start m)
      else if ← call p.roots_due then next 1 <$> took "roots" (p.roots m) else next 0 <$> took "coins" (p.coins m)
    else if n = 1 then next 2 <$> took "toss" (p.toss m)
    else if n = 2 then next (if form = 3 then 3 else 4) <$> took "ready" (p.ready m)
    else if n = 3 then pure (.pool' k (← took "echo" (session.bound.late.Pool.echo p m)).1 4, none')
    else if phase = 1 then next n <$> took "commit" (p.commit m (← seed _ "commit" i b))
    else if step = 0 then next n <$> took "reveal" (p.reveal_for m (← approval k i))
    else if step = 1 then next n <$> took "score" (p.score m)
    else if step = 2 then next n <$> took "prove" (p.prove m) else next n <$> took "answer" (p.answer m)

def whole (form : Nat) : Play Unit := do
  let row ← given "row" (← call (params.row 5#usize 5#usize 3#usize))
  let keys ← (List.range 5).mapM fun i => do call (keygen.enrol (← seed _ "party" i 0))
  let desc ← if form = 1 then must "describe" (keygen.describe row (sliceOf keys))
    else must "describe" (keygen.bound.describe (if form = 2 then .Bound else .Late) row (sliceOf keys))
  let mut held : Array Held := .replicate 5 .seed
  let mut log : ByteArray := .empty
  let mut checked := 0
  while checked < 3 do
    let head := (← input "step").toList.map (·.toNat)
    match head with
    | phase :: step :: replies :: ids =>
      let note (i : Nat) (reply : UInt8) (x : ByteArray) := ⟨#[phase.toUInt8, reply]⟩ ++ le8 step ++ le8 i ++ le8 x.size ++ x
      let asked ← ids.mapM fun _ => input "request"
      for (i, x) in ids.zip asked do log := log ++ note i 0 x
      for (i, x) in ids.zip asked do
        let (h, out) ← act form desc.deref phase step i held[i]! (slice x)
        held := held.set! i h
        if replies = 1 then log := log ++ note i 1 (ofVec out)
    | _ =>
      expect "transcript" (← digest log)
      checked := checked + 1

def main (args : List String) : IO UInt32 := do play (whole ((← IO.getEnv "FORM").bind (·.toNat?) |>.getD 1)) args
