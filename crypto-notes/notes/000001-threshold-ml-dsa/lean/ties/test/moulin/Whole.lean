import Rust.MoulinUnaided.Funs
import Rust.Mldsa.Funs
import Native
import Replay
/-! Whole NAME FILE, built by test/fast/run.py with FAST_FIRST on this folder: plays the run NAME (standard or lattice) of
code/moulin/unaided/tests/vectors/whole.rs on the translated crates from its seeds alone: key generation, a resharing, a batch and
signing. Each line must equal that of FILE (runs.txt or lattice-run.txt), and the translated verifier of the crate mldsa
must accept the signature. -/
open Aeneas Aeneas.Std moulin_mpc moulin_unaided
open Replay hiding must bytes

instance : moulin_unaided.Ext where
  toMoulinMPC := default
  ext_kem_public s := .ok (vec (Native.Kem.publicKey (ofSlice s)))
  ext_encapsulate k r := .ok ((Native.Kem.encapsulate (ofSlice k) (ofArray r)).map fun x => (vec x.1, vec x.2))
  ext_decapsulate s c := .ok ((Native.Kem.decapsulate (ofSlice s) (ofSlice c)).map vec)

/-- The lines of the file that are still to come. -/
abbrev Run := StateT (List String) IO
def say (l : String) : Run Unit := do
  let want := (← get).headD "no line"
  if l ≠ want then throw (.userError s!"differs: {l} | the file has {want}")
  IO.println s!"agrees: {l}"
  (← IO.getStdout).flush
  modify List.tail
def line (nm : String) (y : ByteArray) : Run Unit := say s!"{nm}: {y.size} {Native.hex (Native.sha3_256 y)}"
def must {α : Type} (r : Result α) : Run α := match run r with | .ok a => pure a | .error e => throw (.userError s!"the code fails: {e}")
def passes {α : Type} (r : core.result.Result α error.Abort) : Run α :=
  match r with | .Ok a => pure a | .Err _ => throw (.userError "the code aborts")
def seed (nm purpose : String) (p c : Nat) : Std.Array U8 64#usize :=
  array _ (Native.shake256 ("harness/seed".toUTF8 ++ ⟨((List.range 8).map fun i => (c / 256 ^ i % 256).toUInt8).toArray⟩ ++
    s!"{nm}/{purpose}/{p}".toUTF8) 64)

/-- A party with its next step on incoming bytes, which gives its message or its result. -/
inductive Seat (A : Type) | waits (step : ByteArray → Except String (Option (Option ByteArray × Seat A))) | done (a : A)
instance {A : Type} : Inhabited (Seat A) := ⟨.waits fun _ => .ok none⟩
partial def seat {S C A B A' : Type} (I : session.Session S C A B) (c : C) (f : A → A') (p : session.Party S) : Seat A' :=
  .waits fun y => do
    let (r, p) ← run (session.Party.round I p c (slice y))
    match r with
    | .Err _ => .ok none
    | .Ok (.Send m) | .Ok (.Last m) | .Ok (.Store _ m) => .ok (some (some (ofVec m), seat I c f p))
    | .Ok .Listen => .ok (some (none, seat I c f p))
    | .Ok (.Done a) => .ok (some (none, .done (f a)))
def opening {S C A B A' : Type} (I : session.Session S C A B) (c : C) (f : A → A')
    (start : Slice U8 → Result (core.result.Result (session.Party S × alloc.vec.Vec U8) error.Abort)) : Seat A' :=
  .waits fun y => do
    match ← run (start (slice y)) with
    | .Err _ => .ok none
    | .Ok (p, m) => .ok (some (some (ofVec m), seat I c f p))
/-- The readers take their bytes side by side. It gives none if one of them aborts. -/
def deliver {A : Type} (seats : _root_.Array (Seat A)) (sent : List (Nat × ByteArray)) : Run (Option (_root_.Array (Seat A) × _root_.Array (Option ByteArray))) := do
  let mut seats := seats
  let mut tasks := #[]
  for (j, y) in sent do
    if h : j < seats.size then
      if let .waits step := seats[j] then
        seats := seats.set j (.waits fun _ => .ok none)
        tasks := tasks.push (j, Task.spawn (prio := .dedicated) fun _ => step y)
  let mut out := _root_.Array.replicate seats.size none
  let mut fine := true
  for (j, t) in tasks do
    match ← IO.ofExcept t.get with
    | some (m, s) => seats := seats.set! j s; out := out.set! j m
    | none => fine := false
  return if fine then some (seats, out) else none
def joined (l : List ByteArray) : ByteArray := l.foldl (· ++ ·) .empty
partial def carry {S C A B A' : Type} (I : session.Session S C A B) (c : C) (nm : String) (first : Nat)
    (opened : session.Coordinator S × alloc.vec.Vec U8) (seats : _root_.Array (Seat A')) : Run (Option (B × _root_.Array (Seat A'))) := do
  let task := ofVec opened.2
  line s!"{nm} opens" task
  let rec go (co : session.Coordinator S) (seats : _root_.Array (Seat A')) (sent : List (Nat × ByteArray)) (round : Nat) (done : Option B) := do
    let some (seats, messages) ← deliver seats sent | return none
    if let some b := done then return some (b, seats)
    line s!"{nm} round {round} messages" (joined messages.toList.reduceOption)
    let mut co := co
    for place in (← must (session.Coordinator.owing I co)).val do
      let some m := messages[place.val]! | throw (.userError "a message is missing")
      let (r, co') ← must (session.Coordinator.take I co place (slice m))
      passes r
      co := co'
    let (r, co') ← must (session.Coordinator.close I co c)
    let .Ok turn := r | return none
    let replies ← turn.readers.val.mapM fun p => return (p.val, ofVec (← must (session.Replies.to turn.replies p)))
    if !replies.isEmpty then line s!"{nm} round {round} replies" (joined (replies.map (·.2)))
    go co' seats replies (round + 1) turn.done
  go opened.1 seats ((List.range seats.size).map (·, task)) first none
def results {A : Type} (seats : _root_.Array (Seat A)) : List A := seats.toList.filterMap fun | .done a => some a | _ => none
def ended (nm : String) (passed : Bool) : Run Unit := say s!"{nm}: {if passed then "passes" else "fails"}"

structure Keyed where (ids : List committee.Identity) (com : committee.Committee) (key : share.GroupKey) (shares : List share.Share)
def committee' (nm : String) (o : Nat) : Run (List committee.Identity × committee.Committee) := do
  let ids ← (List.range 3).mapM fun i => must (committee.Identity.new (seed nm "identity" i o))
  let keys ← ids.mapM fun i => return vec (ofSlice (← must i.public_key))
  let some c ← must (committee.Committee.new 2#u8 0#u8 (sliceOf keys) (array _ ⟨_root_.Array.replicate 32 0⟩) (word o))
    | throw (.userError "no committee")
  return (ids, c)
def shown (nm : String) (g : Keyed) : Run Unit := do
  line s!"{nm} public part" (ofVec (← must g.key.write))
  for s in g.shares do line s!"{nm} share {s.index.val}" (ofVec (← must s.write))
def lent (r : core.result.Result Unit error.Abort × crs.Crs) : Run crs.Crs := do passes r.1; return r.2
def indices (l : List UInt8) : Slice U8 := slice ⟨l.toArray⟩

variable {E : Type} (I : engine.Engine E) (nm : String)
partial def keygen' (c : crs.Crs) (n : Nat) : Run (Keyed × crs.Crs) := do
  let (ids, com) ← committee' nm 0
  let c ← lent (← must (moulin_unaided.moulin_mpc.crs.Crs.Insts.Moulin_unaidedPreparePrepare.prepare_keygen c com))
  let J := keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey I
  let seats := ids.zipIdx.map fun (id', i) => opening J c id fun t => keygen.Keygen.party I c id' com t (seed nm "keygen" i n)
  let r ← carry J c s!"{nm} key generation {n}" 0 (← passes (← must (keygen.Keygen.coordinator I com))) seats.toArray
  ended s!"{nm} key generation {n}" r.isSome
  match r with | some (key, seats) => return (⟨ids, com, key, results seats⟩, c) | none => keygen' c (n + 1)
partial def reshare' (g : Keyed) (c : crs.Crs) (n : Nat) : Run (Keyed × crs.Crs) := do
  let (ids, com) ← committee' nm 1
  let S := indices [1, 3]
  let c ← lent (← must (moulin_unaided.moulin_mpc.crs.Crs.Insts.Moulin_unaidedPreparePrepare.prepare_reshare c g.com g.key S))
  let J := reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey I
  let old := ((g.ids.zip g.shares).zipIdx.filter (·.2 ≠ 1)).map fun ((id', s), i) =>
    opening J c (fun _ => none) fun t => do
      let file ← share.Share.key_file s
      let target ← committee.Committee.hash com
      reshare.Reshare.party I c id' s com ⟨file, s.index, target⟩ t (seed nm "reshare" i n)
  let new := ids.zipIdx.map fun (id', i) => opening (reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple I) () some
    fun t => reshare.join.Join.party I id' g.com g.key com t (seed nm "reshare" (i + 3) n)
  let r ← carry J c s!"{nm} resharing {n}" 0 (← passes (← must (reshare.Reshare.coordinator I g.com g.key S com))) (old ++ new).toArray
  ended s!"{nm} resharing {n}" r.isSome
  match r with | some (key, seats) => return (⟨ids, com, key, (results seats).reduceOption⟩, c) | none => reshare' g c (n + 1)
partial def signed (g : Keyed) (c : crs.Crs) (n : Nat) : Run Unit := do
  let S := indices [2, 3]
  let c ← lent (← must (moulin_unaided.moulin_mpc.crs.Crs.Insts.Moulin_unaidedPreparePrepare.prepare_batch c g.com g.key S 4#u8))
  let J := batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared I
  let seats := ((g.ids.zip g.shares).zipIdx.drop 1).map fun ((id', s), i) =>
    opening J c id fun t => batch.Batch.party I c id' s t (seed nm "batch" (i + 3) n)
  let r ← carry J c s!"{nm} batch {n}" 0 (← passes (← must (batch.Batch.coordinator I g.com g.key S 4#u8))) seats.toArray
  ended s!"{nm} batch {n}" r.isSome
  let some (ready, seats) := r | signed g c (n + 1)
  let some msg ← must (sign.formatted (slice .empty) (slice ⟨_root_.Array.replicate 8 0⟩)) | throw (.userError "no message")
  let msg := slice (ofVec msg)
  let some own := g.shares.head? | throw (.userError "no share")
  let file ← must own.key_file
  let K := sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8
  let mut ready := ready
  let mut signers := results seats
  for a in (← must ready.left).val do
    let (opened, ready') ← must (ready.request (sliceOf [a]) msg)
    ready := ready'
    let opened ← passes opened
    let started ← signers.mapM fun p => must (p.sign file.deref (slice (ofVec opened.2)) msg)
    signers := started.map (·.2)
    let seats := started.map fun (r, p) => opening K p id fun _ => .ok r
    let some (sigs, _) ← carry K ready s!"{nm} batch {n} attempt {a.val}" 1 opened seats.toArray | throw (.userError "signing aborts")
    ended s!"{nm} batch {n} attempt {a.val}" !sigs.val.isEmpty
    if let some s := sigs.val.head? then
      line s!"{nm} signature" (ofVec s)
      let pk := slice (ofArray (← must g.key.public_key))
      let accepts (y : ByteArray) := must (mldsa.verify.verify .MlDsa65 pk (slice .empty) (slice ⟨.replicate 8 0⟩) (slice y))
      let y := ofVec s
      if !(← accepts y) || (← accepts (y.set! 0 (y.get! 0 ^^^ 1))) then throw (.userError "the verifier judges wrongly")
      IO.println "the verifier of the crate mldsa accepts the signature, and refuses it with one bit changed"
      return
  signed g c (n + 1)
def whole : Run Unit := do
  let (g, c) ← keygen' I nm (← must crs.Crs.new) 0
  shown s!"{nm} key generation" g
  let (g, c) ← reshare' I nm g c 0
  shown s!"{nm} resharing" g
  signed I nm g c 0

/-! ## The plain engine of the crate's tests, which hides nothing and is not translated -/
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

def main (args : List String) : IO UInt32 := do
  let [nm, file] := args | return 2
  let start ← IO.monoMsNow
  let lines := (← IO.FS.lines file).toList.filter (·.startsWith nm)
  let (_, rest) ← (if nm = "lattice" then whole engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine nm else whole plain nm).run lines
  IO.println s!"lines {lines.length} left {rest.length} seconds {((← IO.monoMsNow) - start) / 1000}"
  return if rest.isEmpty then 0 else 1
