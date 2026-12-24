import Replay
import RimeKem
import Rust.GlazeLeversSign.Funs
import Rust.GlazeSamplesLoad.Funs
import Rust.GlazeLastingLoad.Funs
import Rust.GlazeJoinedTossed.Funs
import Rust.GlazeSamplesRounds.Funs
import Refine.Mldsa.Abs
/-! GlazeLastingRun FILE [NAME]: plays one file of glaze_lasting_record.rs on the translated crate glaze-lasting, or on
glaze-lasting-levers with glaze-lasting-samples. The file holds the calls of one signer, whose store lies in FILE.store, or those of
the coordinator, in signing or in a set-up. Group, key and member are built by the translated code. No call is answered from the file. FIPS 204's Verify in
Lean must accept the signature. -/
open Aeneas Aeneas.Std Replay
open glaze_joined.keys (Group Key)
open glaze_lasting.error (Abort)
open glaze_lasting.member (Member)
abbrev Vec := Aeneas.Std.alloc.vec.Vec
abbrev Told (α : Type) := core.result.Result α Abort
abbrev Fresh := Std.Array U8 32#usize
abbrev Digest := Std.Array U8 64#usize

/-- Load number n has the name n, and five strings of the tossed form run their translated bodies. The other calls that leave the
translation stop the run, so no run that passes has made one. -/
@[reducible] def outside (n : Nat) : glaze_lasting_levers.Ext where
  ext_Load_fresh := .ok ⟨n⟩
  toMoulinMPC := default
  ext_kem_public _ := .fail .panic
  ext_encapsulate _ _ := .fail .panic
  ext_decapsulate _ _ := .fail .panic
  proof_block_commit _ _ _ _ := .fail .panic
  proof_leaf _ _ _ _ := .fail .panic
  proof_prove _ _ _ _ _ _ := .fail .panic
  grid_check _ _ := .fail .panic
  grid_test _ _ _ := .fail .panic
  late_veil _ _ _ _ _ := .fail .panic
  late_nonce _ _ _ _ _ := .fail .panic
  late_Radii_push _ _ _ _ _ := .fail .panic
  late_Radii_root _ _ _ := .fail .panic
  late_Radii_open _ _ _ _ := .fail .panic
  late_bound _ _ _ _ _ _ := .fail .panic
  relation_tossed_root _ := .fail .panic
  relation_tossed_digest _ _ _ := .fail .panic
  relation_radius_mask _ _ := .fail .panic
  relation_sent_radius _ _ := .fail .panic
  sign_tossed_answer _ _ _ _ := .fail .panic
  slots_Shape_bytes _ := .fail .panic
  slots_choose _ _ _ _ _ := .fail .panic
  slots_Slots_new _ _ _ _ := .fail .panic
  slots_Slots_impl_layout _ := .fail .panic
  squares_Squares_new _ _ := .fail .panic
  squares_Squares_impl_stage _ _ := .fail .panic
  squares_Squares_keep _ _ := .fail .panic
  squares_Squares_links _ _ _ := .fail .panic
  tossed_early_commit := glaze_joined_tossed.tossed.early_commit
  tossed_early := glaze_joined_tossed.tossed.early
  tossed_coefficients _ _ := .fail .panic
  tossed_call_secret := glaze_joined_tossed.tossed.call_secret
  tossed_half := glaze_joined_tossed.tossed.half
  tossed_node := glaze_joined_tossed.tossed.node
instance : glaze_lasting_levers.Ext := outside 0

/-! ## The calls of a crate -/
structure Crate where
  (Request Loaded Write Signer Hub Block : Type)
  member : Group → Key → Result (Told Member)
  request : Group → Digest → Slice Usize → Usize → Usize → (kind tree ahead : Nat) → Result (Told Request)
  load : Nat → Member → Slice U8 → Slice U8 → Result (Told (Loaded × Write))
  title : Loaded → Result Digest
  bytes : Write → Result (Slice U8)
  written : Loaded → Write → Result (Told Unit × Loaded)
  marked : Loaded → Result (Told (Vec Usize))
  new : alloc.sync.Arc Group → Key → Result Signer
  start : Signer → Loaded → Request → Slice U8 → U64 → Digest → Result (Told (Vec U8) × Signer)
  round : Signer → Loaded → Slice U8 → Result (Told (Option (Vec U8 ⊕ Write)) × Signer × Loaded)
  resume : Signer → Loaded → Result (Told (Vec U8) × Signer)
  retire : Signer → Usize → Result (Told Unit × Signer)
  (commit score prove : Signer → Loaded → Slice U8 → Fresh → Result (Told (Vec U8) × Signer))
  reveal : Signer → Loaded → Slice U8 → glaze_joined.sign.Approval → Result (Told (Vec U8) × Signer)
  weigh : Signer → Loaded → Slice U8 → Result (Told (Vec U8) × Signer)
  answer : Signer → Loaded → Slice U8 → Result (Told Write × Signer × Loaded)
  pool : Request → Result (Hub × Vec U8)
  take : Hub → Usize → Slice U8 → Result (Told Unit × Hub)
  close : Hub → Result (Told (List (Vec U8)) × Hub)
  replies : Hub → Bool → Result (Told (List (Vec U8)) × Hub)
  state : Hub → Usize → Result (List Bool)
  shown : Hub → Result glaze_joined.pool.Public
  askCommit : glaze_joined.pool.Public → Usize → Result (Vec U8)
  cells : Group → glaze_joined.pool.Public → Usize → Slice (Vec U8) → Result (Option Block)
  askReveal : Block → Result (Vec U8)
  pads : Block → Slice U8 → Slice (Vec U8) → Result (Bool × Block)
  steer : Block → Usize → Result (Option glaze_joined.steer.Pick)
  askScore : Block → Vec (Option glaze_joined.steer.Pick) → Result (Vec U8 × Block)
  scores : Block → Slice (Vec U8) → Result (Bool × Block)
  passing : Block → Hub → Result (Vec Usize)
  call : Block → Hub → Result (Option Usize)
  askProve : Block → Usize → Usize → Result (Vec U8)
  askWeigh : Block → Hub → Slice (Vec U8) → Result (Option (Vec U8) × Block)
  askAnswer : Block → Hub → Slice (Vec U8) → Result (Option (Vec (Vec U8)))
  fix : Signer → Loaded → Slice U8 → Fresh → Result (Told (Vec U8) × Signer) := fun _ _ _ _ => .fail .panic
  (toss opened : Signer → Loaded → Slice U8 → Result (Told (Vec U8) × Signer) := fun _ _ _ => .fail .panic)
  askOpen : Block → Slice (Vec U8) → Result (Option (Vec U8)) := fun _ _ => .fail .panic
  combine : Block → Usize → Slice (Vec U8) → Result (Option (Vec U8))

def inside {α β} (f : α → β) : Told α → Told β | .Ok a => .Ok (f a) | .Err e => .Err e
def first {α β σ} (f : α → β) (x : Result (Told α × σ)) : Result (Told β × σ) := do let (r, s) ← x; pure (inside f r, s)
set_option hygiene false in
/-- The calls that bear the same names in both crates, read in the namespace of the place of use. -/
macro "crate" "with" rest:Lean.Parser.Term.structInstField,* : term => `({
  Request := pool.Request, Loaded := store.Loaded, Write := store.Write, Signer := sign.Signer, Hub := coordinator.Pool,
  Block := coordinator.Block, load := fun n => let _ := outside n; store.load, title := store.Loaded.name,
  bytes := store.Write.bytes, written := store.Loaded.written, marked := store.Loaded.marked, new := sign.Signer.new,
  start := sign.Signer.start, resume := sign.Signer.resume, retire := sign.Signer.retire, commit := sign.Signer.commit,
  round := fun s l m => first (fun | .Send m => some (.inl m) | .Write w => some (.inr w) | .Ready => none) (sign.Signer.round s l m),
  score := sign.Signer.score, prove := sign.Signer.prove, reveal := sign.Signer.reveal, weigh := sign.Signer.weigh,
  answer := sign.Signer.answer, pool := coordinator.Pool.new, take := coordinator.Pool.take, shown := coordinator.Pool.public,
  askCommit := coordinator.commit_request, cells := coordinator.Block.new, askReveal := coordinator.Block.reveal_request,
  pads := coordinator.Block.take_seeds, steer := coordinator.Block.steer, askScore := coordinator.Block.score_request,
  scores := coordinator.Block.take_scores, passing := coordinator.Block.passing, call := coordinator.Block.call,
  askProve := coordinator.Block.prove_request, askWeigh := coordinator.Block.weigh_request, combine := coordinator.Block.combine,
  $rest,* : Crate })

namespace glaze_lasting
def calls : Crate := crate with
  member := member.Member.of, request := fun g n s b c _ tree _ => pool.Request.new g n params.Form.LATE s b c (tree = 1),
  close := fun h => first (·.val) h.close, replies := fun _ _ => .fail .panic, state := fun h _ => [h.ready, h.ready].mapM id,
  askAnswer := coordinator.Block.answer_requests, fix := sign.tossed.Signer.fix, toss := sign.tossed.Signer.call,
  opened := sign.tossed.Signer.open, askOpen := coordinator.Block.open_request
end glaze_lasting
namespace glaze_lasting_levers
open glaze_lasting_samples
def calls : Crate := crate with
  member := member.of, request := fun g n s b c kind tree ahead => pool.Request.new g n params.Form.SAMPLES s b c
    ⟨[class.Class.A, .B, .C, .HashedA, .HashedB].getD kind .HashedC, tree = 1, ahead = 1⟩,
  close := fun h => first (fun _ => []) h.close, replies := fun h w => first (·.val) (h.replies w),
  state := fun h b => [h.ready b, h.over, h.waiting, h.takes_word, h.idle].mapM id,
  askAnswer := fun b _ => b.answer_requests
end glaze_lasting_levers

/-! ## Bytes -/
def numbers (w : Nat) (b : ByteArray) : List Nat :=
  (List.range (b.size / w)).map fun i => (List.range w).foldr (fun k x => 256 * x + b[w * i + k]!.toNat) 0
def arrayOf {α} (n : Usize) (d : α) (l : List α) : Std.Array α n := if h : l.length = n.val then .from l h else .repeat n d
def polys (label : String) : Play (List (Std.Array I64 256#usize)) := do
  return (((numbers 8 (← input label)).map fun x => (⟨BitVec.ofNat 64 x⟩ : I64)).toChunks 256).map (arrayOf _ 0#i64)
partial def strings (b : ByteArray) (i : Nat := 0) : List ByteArray :=
  if i < b.size then
    let n := (numbers 4 (b.extract i (i + 4))).headD 0
    b.extract (i + 4) (i + 4 + n) :: strings b (i + 4 + n)
  else []
def little (w : Nat) (l : List Int) : ByteArray :=
  l.foldl (fun b x => (List.range w).foldl (fun b k => b.push ((x % 256 ^ w).toNat / 256 ^ k).toUInt8) b) .empty
def joined (l : List (Vec U8)) : ByteArray := l.foldl (fun b x => b ++ little 4 [x.length] ++ ofVec x) .empty
def keysOf (b : ByteArray) : List Fresh := (List.range (b.size / 32)).map fun i => array _ (b.extract (32 * i) (32 * i + 32))
def small (l : List Nat) : ByteArray := ⟨(l.map (·.toUInt8)).toArray⟩
deriving instance Repr for moulin_mpc.error.Abort, glaze_lasting.error.Abort
def last {α} [Repr α] (x : α) : String := ((toString (repr x)).splitOn ".").getLast!
def told {α} (f : α → ByteArray) : Told α → ByteArray
  | .Ok v => small [0] ++ f v
  | .Err (.Engine e) => small [1] ++ s!"Engine({last e})".toUTF8
  | .Err e => small [1] ++ (last e).toUTF8
def found {α} (f : α → ByteArray) : Option α → ByteArray | some v => small [0] ++ f v | none => small [1]

/-! ## The plays -/
/-- The calls of the file in their order: each gets its name and two inputs, and what it gives is compared. -/
partial def each {σ} (s : σ) (f : σ → String → ByteArray → ByteArray → Play (ByteArray × σ)) : Play Unit := do
  unless (← get).lines.any (·.1 = "call") do return
  let what := String.fromUTF8! (← input "call")
  let start ← IO.monoMsNow
  let (r, s) ← f s what (← input what) (← input s!"{what} more")
  let before := (← get).differ.length
  expect s!"{what} gives" r
  let shown := if r.size < 30 ∧ r[0]? = some 1 then String.fromUTF8? (r.extract 1 30) |>.getD "" else ""
  if before = 0 ∧ (← get).differ.length = 1 then IO.println s!"first differs: {what} {shown}"
  IO.eprintln s!"{what} {if (← get).differ.length = before then "agrees" else "differs"} {shown} in {(← IO.monoMsNow) - start} ms"
  each s f

def signer (c : Crate) (g : Group) (list : glaze_joined.keys.List) (set : List Usize) (store : ByteArray)
    (request : Digest → Result (Told c.Request)) : Play Unit := do
  let [id, scale] := numbers 8 (← input "numbers") | throw "no key"
  let (share, rest) := (← polys "share", ← polys "rest")
  let kappa := arrayOf _ 0#i32 ((numbers 8 (← input "kappa")).map fun x => ⟨BitVec.ofNat 32 x⟩)
  let pairs := keysOf (← input "pairs")
  let key ← must "checked" (glaze_joined.keys.checked g.digest list ⟨usize id, g.row.core.number, g.row.form, vecOf set, vecOf share,
    vecOf rest, ⟨BitVec.ofNat 64 scale⟩, kappa, vecOf pairs, array _ .empty⟩)
  expect "inverse" (little 16 ((key.tested.inverse.val ++ key.tested.phi.val).map (·.val)))
  let member ← must "member" (c.member g key)
  let store := if (← get).flip = "store" then store.set! 300 (store[300]! ^^^ 1) else store
  each (← call (c.new ⟨g⟩ key), store, 0, (none : Option (c.Loaded × c.Request)), (none : Option c.Write))
    fun (s, store, loads, held, owed) what m more => do
    if what = "load" then
      let place := (numbers 8 more).headD 0
      let store := if more.size = 0 then store else
        (store.set! place (store[place]! ^^^ 1)).extract 0 (store.size - 32) ++ more.extract 8 40
      let (l, w) ← must "load" (c.load (loads + 1) member (slice store) (slice m))
      let title ← call (c.title l)
      return (small [0] ++ ofArray title ++ ofSlice (← call (c.bytes w)), s, store, loads + 1,
        some (l, ← must "request" (request title)), some w)
    let (l, r) ← given "load" held
    let (msg, fresh) := (slice m, array 32#usize more)
    let reply (x : Result (Told (Vec U8) × c.Signer)) := do
      let (x, s) ← call x
      pure (told ofVec x, s, store, loads, held, owed)
    let step (x : Result (Told (Option (Vec U8 ⊕ c.Write)) × c.Signer × c.Loaded)) (tag : ByteArray) := do
      let (x, s, l) ← call x
      let owed := match x with | .Ok (some (.inr w)) => some w | _ => owed
      let bytes ← match x with | .Ok (some (.inr w)) => ofSlice <$> call (c.bytes w) | _ => pure .empty
      pure (told (α := Option (Vec U8 ⊕ c.Write)) (fun | some (Sum.inl m) => small [0] ++ ofVec m | some (.inr _) => tag ++ bytes | none => small [2]) x,
        s, store, loads, some (l, r), owed)
    match what with
    | "start" => reply (c.start s l r msg (word ((numbers 8 (more.extract 64 72)).headD 0)) (array _ (more.extract 0 64)))
    | "round" => step (c.round s l msg) (small [1])
    | "answer" => step (first (fun w => some (.inr w)) (c.answer s l msg)) .empty
    | "resume" => reply (c.resume s l)
    | "commit" => reply (c.commit s l msg fresh)
    | "reveal" => reply (c.reveal s l msg ⟨key.group, key.set.deref, slice more⟩)
    | "score" => reply (c.score s l msg fresh)
    | "prove" => reply (c.prove s l msg fresh)
    | "weigh" => reply (c.weigh s l msg)
    | "fix" => reply (c.fix s l msg fresh)
    | "toss" => reply (c.toss s l msg)
    | "open" => reply (c.opened s l msg)
    | "retire" => reply (first (fun _ => vecOf []) (c.retire s (usize m[0]!.toNat)))
    | "written" =>
      let some w := owed | return (.empty, s, store, loads, held, owed)
      let (x, l) ← call (c.written l w)
      pure (told (fun _ => .empty) x, s, store, loads, some (l, r), none)
    | _ => pure (told (fun (x : Vec Usize) => small (x.val.map UScalar.val)) (← call (c.marked l)), s, store, loads, held, owed)

def plain (b : ByteArray) : Common.Bytes := b.toList.map fun x => .ofNat 256 x.toNat
/-- The streams of the test's own Keccak, which is faster than the specification's and is compared with it at some places. -/
def stream (f : RimeKem.Bytes → Nat → RimeKem.Bytes) (y : Common.Bytes) (i : Nat) : Fin 256 :=
  .ofNat 256 (f (y.toArray.map (·.val.toUInt8)) (i + 1))[i]!.toNat
def xof : Fips204.Xof := ⟨stream RimeKem.shake256, stream RimeKem.shake128⟩
def agrees (y : Common.Bytes) : Bool :=
  [0, 135, 136, 167, 168, 400].all fun i => xof.H y i = Fips204.real.H y i ∧ xof.G y i = Fips204.real.G y i
def verified (g : Group) (message σ : ByteArray) : Bool :=
  let P := match g.row.core.format with | .MlDsa65 => Fips204.ml65 | .MlDsa87 => Fips204.ml87
  let verdict (m : ByteArray) := Fips204.verify P xof Refine.Mldsa.used (plain (ofVec g.public.pk)) (plain m) (plain σ) []
  agrees ((plain σ).take 300) ∧ verdict message = some (some true) ∧ verdict (message.push 0) = some (some false)

def coordinator (c : Crate) (g : Group) (request : c.Request) : Play Unit := do
  let (h, _) ← call (c.pool request)
  each (h, ← call (c.shown h), (none : Option c.Block), ByteArray.empty) fun (h, p, block, message) what m more => do
    let (replies, x, y) := (sliceOf ((strings m).map vec), usize (m[0]?.getD 0).toNat, usize (more[0]?.getD 0).toNat)
    let hub (r : Result (Told (List (Vec U8)) × c.Hub)) := do let (r, h) ← call r; pure (told joined r, h, p, block, message)
    let same (r : ByteArray) := (r, h, p, block, message)
    match what with
    | "abs" =>
      let sizes ← (numbers 16 m).mapM fun x => call (glaze_lasting_levers.core.num.I128.abs ⟨BitVec.ofNat 128 x⟩)
      return same (little 16 (sizes.map (·.val)))
    | "pool" => let (h, task) ← call (c.pool request); pure (ofVec task, h, p, none, message)
    | "take" => hub (first (fun _ => []) (c.take h y (slice m)))
    | "close" => hub (c.close h)
    | "replies" => hub (c.replies h (x.val = 1))
    | "state" => return same (small ((← call (c.state h x)).map (·.toNat)))
    | "public" => let p ← call (c.shown h); pure (ofArray p.sid, h, p, block, message)
    | "ask commit" => return same (ofVec (← call (c.askCommit p x)))
    | "cells" =>
      let b ← given "cells" (← call (c.cells g p y replies))
      pure (ofVec (← call (c.askReveal b)), h, p, some b, message)
    | _ =>
    let b ← given "block" block
    match what with
    | "pads" =>
      let (true, b) ← call (c.pads b (slice more) replies) | return same (small [1])
      let picks ← (List.range g.row.core.per_block.val).mapM fun k => call (c.steer b (usize k))
      let (ask, b) ← call (c.askScore b (vecOf picks))
      pure (small [0] ++ ofVec ask, h, p, some b, more)
    | "scores" => let (r, b) ← call (c.scores b replies); pure (small [r.toNat], h, p, some b, message)
    | "passing" => return same (small ((← call (c.passing b h)).val.map (·.val) ++ [((← call (c.call b h)).map (·.val)).getD 255]))
    | "ask prove" => return same (ofVec (← call (c.askProve b x y)))
    | "proofs" => let (r, b) ← call (c.askWeigh b h replies); pure (found ofVec r, h, p, some b, message)
    | "secrets" => return same (found ofVec (← call (c.askOpen b replies)))
    | "checks" => return same (found (fun (x : Vec (Vec U8)) => joined x.val) (← call (c.askAnswer b h replies)))
    | _ =>
      let σ ← call (c.combine b y replies)
      if let some σ := σ then
        unless verified g message (ofVec σ) do throw "Verify refuses"
        IO.println "Verify accepts"
      return same (found ofVec σ)

/-! ## The set-up, on the plain engine of moulin-mpc's tests, which hides nothing and is not translated (as in moulin/Whole.lean) -/
namespace Engine
open moulin_mpc
structure Plain where (setting : engine.Setting) (values : _root_.Array Nat) (holds : Bool)
def modP : Nat := 16476570255361
abbrev fp := moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
def nats (v : alloc.vec.Vec U64) : _root_.Array Nat := (v.val.map (·.val)).toArray
def values (a : _root_.Array Nat) : Slice U64 := sliceOf (a.toList.map word)
def back {α : Type} (x : Except String α) : Result α := match x with | .ok a => .ok a | .error _ => .fail .panic
def drawn (d : engine.sample.Draws) (title : String) (n : Nat) : Except String (alloc.vec.Vec U64) := do
  let (.Ok v, _) ← run (hash.uniform fp (← run (d.stream (slice title.toUTF8) 0#u16)) (usize n)) | throw "draw"
  return v
def written (x : Slice U64) : Except String (alloc.vec.Vec (alloc.vec.Vec U8)) := do
  return vecOf [← run (moulin_core.pack.write_values fp x)]
def plain : engine.Engine Plain where
  sealedSealedInst := {}
  fields s L n := back do match s with
    | .Upload => return vecOf [← run (wire.Field.values (← run L.fresh).end)]
    | .Multiply => return vecOf [← run (engine.products_field L n (← run (moulin_core.pack.Vector.values 16384#usize)))]
    | _ => return vecOf []
  upload _ s d := back do
    let v ← drawn d "upload" (← run s.layout.fresh).end.val
    return (⟨s, #[], false⟩, ← written v.deref, v)
  joint_key e l i _ _ := back do
    let mut x := nats (← run (l.values fp i))
    for p in [0:(← run (layout.Layout.impl.pairs e.setting.layout)).val] do
      let [a, b] := (← run (e.setting.layout.pair (usize p))).val | throw "pair"
      for c in [0:16384] do x := x.push (x[16384 * a.val + c]! * x[16384 * b.val + c]! % modP)
    return (vecOf [], { e with values := x })
  multiply e _ _ _ _ d := back do
    let r ← run e.setting.layout.products
    let places := List.range' r.start.val (r.end.val - r.start.val)
    let shown ← places.mapM fun p => run (layout.Layout.impl.shown e.setting.layout (usize p))
    let masks := nats (← drawn d "products" (shown.count false))
    let mut sent := #[]
    let mut held := #[]
    let mut k := 0
    for (p, s) in places.zip shown do
      let m := if s then 0 else masks[k]!
      if !s then k := k + 1
      sent := sent.push (((if e.setting.place.val = 0 then e.values[p]! else 0) + m) % modP)
      held := held.push ((modP - m) % modP)
    return (.Ok (← written (values sent), vecOf (held.toList.map word)), e)
  slots _ x := .ok (vecOf (x.val.map fun a => word (a.val % modP)))
  projected e _ _ := .ok (.Ok (), e)
  commit e _ t p _ := back do
    let mut holds := true
    for lane in [0, 1, 2] do
      let (w, total) ← run (engine.openings.weigh t p (usize lane))
      holds := holds && ((nats w).zipWith (· * ·) e.values).foldl (· + ·) 0 % modP == total.val
    return (.Ok (vecOf []), { e with holds })
  respond e _ _ _ := .ok (.Ok (vecOf []), e)
  check e _ _ _ := .ok (if e.holds then .Ok () else .Err .Openings)
end Engine

structure Setup where
  (Request Party Hub : Type)
  request : Digest → Usize → Usize → List Nat → Result (Told Request)
  expand : Request → moulin_mpc.crs.Crs → Result moulin_mpc.crs.Crs
  start : moulin_mpc.crs.Crs → Member → Request → Slice U8 → U64 → Digest → Result (Told (Party × Vec U8))
  round : Party → moulin_mpc.crs.Crs → Slice U8 → Result (ByteArray × Party)
  hub : Request → Result (Hub × Vec U8)
  take : Hub → Usize → Slice U8 → Result (Told Unit × Hub)
  close : Hub → Result (Told (Vec (Vec U8) × Option Digest) × Hub)
set_option hygiene false in
macro "setup" "with" form:term : term => `({
  Request := setup.Request, Party := setup.Party Engine.Plain, Hub := setup.coordinator.Coordinator Engine.Plain,
  request := fun key t n x => setup.Request.new key t n ($form x), expand := setup.Request.expand,
  start := setup.Party.start ⟨Engine.plain, {}⟩, hub := setup.coordinator.Coordinator.new Engine.plain,
  take := setup.coordinator.Coordinator.take Engine.plain, close := setup.coordinator.Coordinator.close Engine.plain,
  round := fun p crs m => setup.Party.round ⟨Engine.plain, {}⟩ p crs m >>= fun
    | (.Ok (.Send m), p) => pure (small [0, 0] ++ ofVec m, p)
    | (.Ok (.Done s), p) => s.write >>= fun (a, b) => pure (small [0, 1] ++ ofVec a.val ++ ofVec b, p)
    | (.Err e, p) => pure (told id (.Err e), p) : Setup })
namespace glaze_lasting
def making : Setup := setup with fun x => ⟨⟨BitVec.ofNat 8 x[0]!⟩, usize x[1]!, usize x[2]!⟩
end glaze_lasting
namespace glaze_lasting_samples
def making : Setup :=
  setup with fun x => ⟨⟨BitVec.ofNat 8 x[0]!⟩, usize x[1]!, usize x[2]!, arrayOf _ 0#usize [usize x[3]!, usize x[4]!]⟩
end glaze_lasting_samples

def made : Play Unit := do
  let design :: t :: n :: i :: form := numbers 1 (← input "setup") | throw "no set-up"
  let c := if design = 0 then glaze_lasting.making else glaze_lasting_samples.making
  let key := array _ (← input "key")
  let request ← must "request" (c.request key (usize t) (usize n) form)
  if i = n then
    each (← call (c.hub request)).1 fun h what m more => do
      match what with
      | "hub" => let (h, task) ← call (c.hub request); pure (ofVec task, h)
      | "take" => let (r, h) ← call (c.take h (usize more[0]!.toNat) (slice m)); pure (told (fun _ => .empty) r, h)
      | _ => let (r, h) ← call (c.close h); pure (told (fun (x, y) => joined x.val ++ (y.map ofArray).getD .empty) r, h)
  else
    let member ← must "member" (Member.tested key (usize i) (usize t) (sliceOf (keysOf (← input "pairs"))))
    let crs ← call (moulin_mpc.crs.Crs.new >>= c.expand request)
    each (none : Option c.Party) fun p what m more => do
      if what = "begin" then
        let r ← call (c.start crs member request (slice m) (word ((numbers 8 (more.extract 64 72)).headD 0)) (array _ (more.extract 0 64)))
        pure (told (ofVec ·.2) r, match r with | .Ok x => some x.1 | .Err _ => none)
      else let (r, p) ← call (c.round (← given "start" p) crs (slice m)); pure (r, some p)

def main (args : List String) : IO UInt32 := play (args := args) do
  if (← get).lines.any (·.1 = "setup") then return ← made
  let [design, row, listed, blocks, groups, kind, tree, ahead, _] := numbers 1 (← input "case") | throw "no case"
  let c := if design = 0 then glaze_lasting.calls else glaze_lasting_levers.calls
  let (number, sets) : U8 × _ := (⟨BitVec.ofNat 8 row⟩, (strings (← input "sets")).map (numbers 1))
  let masks := sets.map fun s => (⟨BitVec.ofNat 32 (s.map (2 ^ ·)).sum⟩ : U32)
  let form := if design = 0 ∧ kind = 1 then glaze_joined.form.Form.TOSSED else .PLAIN
  let list ← given "list" (← call (glaze_joined.keys.List.formed form (sliceOf [number]) (sliceOf masks)))
  let formed ← given "row" (← call (list.row number))
  let p ← call (glaze.fips.Public.from_parts formed.core.format (array _ (← input "rho")) (sliceOf (← polys "t1")) (sliceOf (← polys "t0")))
  expect "pk" (ofVec p.pk)
  let file := slice (← input "file")
  let kept : glaze.centred.Passed := 
    ⟨number, ← call (glaze.centred.digest p.rho file >>= glaze_joined.install.kept_digest formed), array _ .empty⟩
  let installed ← must "install" (glaze_joined.install.install p list number file (some kept))
  let centre ← polys "centre"
  let g ← must "group" (glaze_joined.keys.group p (if centre.isEmpty then none else some (vecOf centre)) installed)
  expect "group" (ofArray g.digest)
  expect "name" (ofArray g.«name»)
  let set := (sets.getD listed []).map usize
  let request (title : Digest) := c.request g title (sliceOf set) (usize blocks) (usize groups) kind tree ahead
  if (← get).lines.any (·.1 = "numbers") then signer c g list set (← IO.FS.readBinFile (args.headD "" ++ ".store")) request
  else coordinator c g (← must "request" (request (array _ (← input "store name"))))
