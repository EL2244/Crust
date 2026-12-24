import Replay
import RimeKem
import Rust.MldsaListed.Funs
import Refine.Mldsa.Abs
import Rust.PingoHelpedKeys.Funs
/-! PingoHelpedRun FILE [PURPOSE PARTY]: the translated crate glaze-helped on code/glaze/helped/vectors/runs.txt, step for step as
tests/vectors.rs of the crate: key generation, load, keys, a pool on the engine, blocks to a signature, and blocks to a further call.
CASE names the key. The stand-ins are the test's own ML-KEM, the translated ML-DSA-87, a propose that leaves each value to the integer
program, and the model's integer program for the matrix. FIPS 204's Verify in Lean must accept the signature. The control flips the
first bit of the seeds of one purpose and party. -/
open Aeneas Aeneas.Std Replay glaze_helped
open coordinator (Coordinator)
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
instance : glaze_helped.Ext := { toPingo := schemes.toExt }

/-! ## Seeds, digests and the transcript of the harness -/
def le8 (n : Nat) : ByteArray := ⟨Array.ofFn (n := 8) fun i => (n / 256 ^ i.val % 256).toUInt8⟩
def seed (n : Usize) (purpose : String) (party counter : Nat) : Play (Std.Array U8 n) := do
  let b := RimeKem.shake256 ("harness/seed".toUTF8 ++ le8 counter ++ s!"vectors/{purpose}/{party}".toUTF8).data n.val
  return array n ⟨if (← get).flip = s!"{purpose} {party}" then b.set! 0 (b[0]! ^^^ 1) else b⟩
def digest (b : ByteArray) : Play ByteArray := ofArray <$> call (mldsa.keccak.Xof.shake256 >>= (·.with (slice b)) >>= (·.digest32))
structure Meter where
  (phase step : Nat := 0) (log : ByteArray := .empty)
abbrev Run := StateT Meter Play
def begin (phase : Nat) : Run Unit := modify fun m => { m with phase, step := 0 }
def note (step party : Nat) (reply : Bool) (x : Vec U8) : Run Unit := modify fun m =>
  { m with log := m.log ++ ⟨#[m.phase.toUInt8, reply.toUInt8]⟩ ++ le8 step ++ le8 party ++ le8 x.length ++ ofVec x }
/-- A delivery to the listed parties, with their states, and with replies if it is a round. -/
def deliver {σ τ} (replies : Bool) (ids : List Nat) (states : List σ) (sent : List (Vec U8)) (f : Nat → σ → Slice U8 → Play (τ × Vec U8)) :
    Run (List τ × List (Vec U8)) := do
  let step := (← get).step
  modify fun m => { m with step := step + 1 }
  for (i, x) in ids.zip sent do note step i false x
  let done ← (ids.zip (states.zip sent)).mapM (m := Play) fun (i, s, x) => f i s x.deref
  if replies then for (i, y) in ids.zip done do note step i true y.2
  return done.unzip
def took {α σ} (what : String) (r : Result (core.result.Result α pingo.Abort × σ)) : Play (σ × α) := do
  let (a, s) ← call r
  return (s, ← unwrap what a)
def text (label value : String) : Play Unit := do
  let c ← get
  let (_, want) :: rest := c.lines.dropWhile (·.1 ≠ label) | throw s!"no line {label}"
  set (if want = value then { c with lines := rest, agree := c.agree + 1 } else { c with lines := rest, differ := label :: c.differ })

def plain (b : ByteArray) : Common.Bytes := b.toList.map fun x => .ofNat 256 x.toNat
/-- The streams of the test's own Keccak, which is compared with the specification's at some places. -/
def stream (f : RimeKem.Bytes → Nat → RimeKem.Bytes) (y : Common.Bytes) (i : Nat) : Fin 256 :=
  .ofNat 256 (f (y.toArray.map (·.val.toUInt8)) (i + 1))[i]!.toNat
def xof : Fips204.Xof := ⟨stream RimeKem.shake256, stream RimeKem.shake128⟩
def verified (pk ctx message σ : ByteArray) : Play Unit := do
  let verdict (m : ByteArray) := Fips204.verify Fips204.ml65 xof Refine.Mldsa.used (plain pk) (plain m) (plain σ) (plain ctx)
  let y := (plain σ).take 300
  unless [0, 135, 136, 167, 168, 400].all (fun i => xof.H y i = Fips204.real.H y i ∧ xof.G y i = Fips204.real.G y i) ∧
    verdict message = some (some true) ∧ verdict (message.push 0) = some (some false) do throw "Verify refuses"
  IO.println "Verify accepts"

/-! ## The run -/
structure Case where
  (kind : rows.Kind) (stock : Bool) (n active : Nat) (lists : List (List Nat)) (set named approvers : List Nat)
def teams : List (List Nat) := (List.range 6).map fun m => (List.range (if m = 5 then 5 else 4)).map (4 * m + ·)
def caseOf : String → Option Case
  | "ramp 5 3" => some ⟨.Ramp, false, 5, 3, [], .range 5, [], [0, 2, 4]⟩
  | "ramp 9 5" => some ⟨.Ramp, false, 9, 5, [], .range 9, [], [0, 1, 4, 7, 8]⟩
  | "triangle 7 4" => some ⟨.Triangle, false, 7, 4, [[0, 1], [2, 3], [4, 5, 6]], .range 7, [1, 3, 4, 6], [0, 3, 4, 6]⟩
  | "stock 5 3" => some ⟨.Triangle, true, 5, 3, [[0, 1], [2, 3, 4]], .range 5, [1, 2, 4], [1, 3, 4]⟩
  | "teams 25 6" => some ⟨.Teams, false, 25, 6, teams, [1, 4, 5, 6, 7, 9, 13, 17, 21], [1, 5, 9, 13, 17, 21], [0, 1, 5, 22, 23]⟩
  | _ => none
def bits (l : List Nat) : U64 := word (l.map (2 ^ ·)).sum
def places (l : List Nat) : Slice Usize := sliceOf (l.map usize)
def ctx : ByteArray := "vectors".toUTF8
def msg : ByteArray := "a message".toUTF8

/-- Key generation, with the group of verify and the stores of load. -/
def generate (k : Case) : Run (key.Group × List key.Store) := do
  let row ← given "row" (← call (rows.find k.kind k.stock (usize k.n) (usize k.active)))
  let plan ← must "plan" (rows.Plan.new row (usize (row.base.f.val + 1)) (sliceOf (k.lists.map bits)))
  let all := List.range k.n
  let own ← all.mapM (m := Play) fun i => seed 64#usize "party" i 0
  let keys ← own.mapM (m := Play) fun s => call (pingo.keygen.enrol s)
  let desc := (← must "describe" (keygen.describe plan (sliceOf keys))).deref
  begin 0
  let mut relay ← must "relay" (keygen.Relay.new desc)
  let (runs, first) ← deliver true all own (all.map fun _ => vecOf []) fun i s _ => do
    must "start" (keygen.KeyGen.start s (← call (pingo.keygen.digest desc)) (usize i) desc (← seed _ "run" i 0))
  let mut runs := runs
  let mut sent := first
  for _ in [0:3] do
    let (r, each) ← took "round" (keygen.Relay.impl.round relay (sliceOf sent))
    relay := r
    (runs, sent) ← deliver true all runs each.val fun _ g m => do
      let .Send g out ← must "reply" (keygen.KeyGen.reply g m) | throw "early certificate"
      pure (g, out)
  let (r, each) ← took "round" (keygen.Relay.impl.round relay (sliceOf sent))
  let (disks, signed) ← deliver true all runs each.val fun _ g m => do
    let .Certify record stored out ← must "reply" (keygen.KeyGen.reply g m) | throw "no certificate"
    pure ((record, stored.val), out)
  let (_, certs) ← took "round" (keygen.Relay.impl.round r (sliceOf signed))
  let (stores, _) ← deliver false all disks certs.val fun i d m => do
    pure (← must "load" (keygen.load desc (← call (pingo.key.kid d.1.deref), usize i) d.2.deref m), vecOf [])
  let some (record, _) := disks.head? | throw "no record"
  let some store := stores.head? | throw "no store"
  return (← must "verify" (keygen.verify desc store.group.val.kid record.deref (certs.val.headD (vecOf [])).deref), stores)

abbrev Pools := List (Nat × session.Pool)
/-- A round on the pools of the listed parties. -/
def turn (replies : Bool) (ids : List Nat) (pools : Pools) (sent : List (Vec U8))
    (f : Nat → session.Pool → Slice U8 → Play (session.Pool × Vec U8)) : Run (Pools × List (Vec U8)) := do
  let mine ← ids.mapM (m := Play) fun i => given "pool" (pools.lookup i)
  let (next, out) ← deliver replies ids mine sent f
  return (pools.map fun (i, p) => (i, ((ids.zip next).lookup i).getD p), out)

partial def pool (keys : List key.Key) (k : Case) : Run (Coordinator × Pools × List Nat) := do
  begin 1
  let some first := keys.head? | throw "no key"
  let order := first.order.val.map (·.val)
  let layout : pingo.engine.Layout := ⟨10#usize, 6#usize⟩
  let toAll (x : Vec U8) := order.map fun _ => x
  let (c, request) ← must "new" (Coordinator.new first.group (places k.set) (places k.named) layout)
  let (named, fresh) ← deliver true order keys (toAll request) fun i key m => do
    must "name" (session.Pool.name ⟨key⟩ m layout (← seed _ "name" i 0))
  let (c, list) ← took "named" (c.named (sliceOf fresh))
  let (p, s) ← turn true order (order.zip named) (toAll list) fun _ p m => took "start" (p.start m)
  let rec coins (c : Coordinator) (p : Pools) (s : List (Vec U8)) : Run (Coordinator × Pools × List (Vec U8)) := do
    match ← took "coins" (Coordinator.impl.coins c (sliceOf s)) with
    | (c, .Coins m) => let (p, s) ← turn true order p (toAll m) fun _ p m => took "coins" (p.coins m); coins c p s
    | (c, .Roots m) =>
      let (p, s) ← turn true order p m.val fun i p m => do took "roots" (p.roots m (← seed _ "roots" i 0))
      pure (c, p, s)
  let (c, p, roots) ← coins c p s
  let (c, lists) ← took "rooted" (c.rooted (sliceOf roots))
  let (p, points) ← turn true order p lists.val fun _ p m => took "toss" (p.toss m)
  let (c, toss) ← took "tossed" (c.tossed (sliceOf points))
  let (p, _) ← turn false order p (toAll toss) fun _ p m => do pure ((← took "ready" (p.ready m)).1, vecOf [])
  return (c, p, order)

/-- One block. It gives the pools, and at a call the session and the proofs, with the signature if last is false. -/
partial def block (k : Case) (c : Coordinator) (stores : List key.Store) (order : List Nat) (p : Pools) (b : Nat) (last : Bool) :
    Run (Pools × Option (coordinator.Session × ByteArray × Option (Vec U8))) := do
  let purpose (x : String) := if last then s!"last {x}" else x
  let active := (← call (c.actives (usize b))).val.map fun a => order[a.val]!
  let toAll (x : Vec U8) := active.map fun _ => x
  let (did, kid) := (c.group.val.did, c.group.val.kid)
  begin 1
  let (p, sent) ← turn true active p (toAll (← call (c.commit (usize b)))) fun i p m => do took "commit" (p.commit m (← seed _ (purpose "commit") i b))
  let summed ← must "committed" (c.committed (usize b) (sliceOf sent))
  begin 2
  let (s, each) ← must "reveal" (c.reveal summed (bits k.approvers) (slice ctx) (slice msg))
  let away := k.approvers.filter (· ∉ k.set)
  let keepers ← call (c.keepers (usize b))
  let asked := order ++ away
  let (next, sent) ← deliver true asked (asked.map fun i => p.lookup i) (each.val ++ away.map fun _ => keepers) fun i q m => do
    match q with
    | some q =>
      let (q, out) ← took "reveal" (if i ∈ k.approvers then q.approve m ⟨did, kid, vecOf (k.set.map usize), usize i, vec ctx, vec msg⟩ else q.help m)
      pure (some q, out)
    | none => pure (none, ← must "approve" ((← given "store" stores[i]?).approve m ⟨did, kid, usize i, vec ctx, vec msg⟩))
  let p : Pools := (asked.zip next).filterMap fun (i, q) => q.map (i, ·)
  let (s, request) ← took "revealed" (c.revealed s (sliceOf ((List.range k.n).map fun i => ((asked.zip sent).lookup i).getD (vecOf []))))
  unless ← call (c.opened s) do throw "not opened"
  let (p, sent) ← turn true active p (toAll request) fun i p m => do took "score" (p.score m (← seed _ (purpose "score") i b))
  let rec passed (s : coordinator.Session) (from' : Nat) : Play coordinator.Session := do
    match ← took "scored_from" (c.scored_from s (sliceOf sent) (usize from')) with
    | (s, some (a, _)) => passed s (a.val + 1)
    | (s, none) => pure s
  let s ← if last then pure s else passed s 0
  let (s, some (_, request)) ← took "scored" (c.scored s (sliceOf sent)) | return (p, none)
  let (p, proofs) ← turn true active p (toAll request) fun _ p m => took "prove" (p.prove m)
  let (s, each) ← took "proved" (c.proved s (sliceOf proofs))
  let joined := proofs.foldl (· ++ ofVec ·) .empty
  if last then return (p, some (s, joined, none))
  let (p, sent) ← turn true order p each.val fun _ p m => took "answer" (p.answer m)
  return (p, some (s, joined, ← must "answered" (c.answered s (sliceOf sent))))

def whole (case : String) : Run Unit := do
  let k ← given "case" (caseOf case)
  let (group, stores) ← generate k
  expect s!"{case}, transcript of key generation" (← digest (← get).log)
  expect s!"{case}, kid" (ofArray group.kid)
  let order ← must "places" (group.places (places k.set) (places k.named))
  let keys ← order.val.mapM (m := Play) fun i => do must "key" ((← given "store" stores[i.val]?).key (places k.set) (places k.named))
  let (c, pools, order) ← pool keys k
  for (what, value) in [("pid", c.pid), ("lst", c.lst), ("tr", c.tr)] do expect s!"{case}, {what}" (ofArray value)
  expect s!"{case}, transcript with the pool" (← digest (← get).log)
  let mut p := pools
  let mut next := 0
  let mut signature := none
  while signature.isNone ∧ next < 10 do
    let (q, out) ← block k c stores order p next false
    p ← q.mapM (m := Play) fun (i, x) => do pure (i, ← call (x.close (usize next)))
    signature := out.bind (·.2.2)
    next := next + 1
  let σ := ofVec (← given "signing" signature)
  verified (ofVec group.public.pk) ctx msg σ
  text s!"{case}, blocks used" (toString next)
  expect s!"{case}, transcript with the signature" (← digest (← get).log)
  expect s!"{case}, signature" (← digest σ)
  while next < 10 do
    let (q, out) ← block k c stores order p next true
    p := q
    if let some (s, proofs, _) := out then
      text s!"{case}, next block with a call" (toString next)
      expect s!"{case}, its ct" (ofArray s.ct)
      expect s!"{case}, its proofs" (← digest proofs)
      expect s!"{case}, its view" (ofArray s.view)
      break
    next := next + 1

def main (args : List String) : IO UInt32 := do play ((whole ((← IO.getEnv "CASE").getD "")).run' {}) args
