import KemCall
import Rust.MoulinBlock.Funs
import Rust.Mldsa.Funs
/-! The translated crates moulin-block, moulin-lines, moulin-unaided, moulin-mpc and moulin-core on code/moulin/block/vectors: the layout
and the maps of block.txt, and the whole runs from the seeds of the identities to the signatures, which the translated ML-DSA
verifier must accept. Hash calls run their translated bodies (folder moulin-real), ML-KEM is an outside program, and the plain
engine of the tests, which has no translation, is written here on translated calls. Arguments: the folder of the vectors, the
name of a file without its ending and, as a control, the name of an input whose first bit flips. Each line also goes to the
error stream as it is formed, after the time in milliseconds. -/
open Aeneas Aeneas.Std Replay moulin_core moulin_mpc

/-- Blocks of translated calls in Lean's own notation. -/
abbrev Block := Except String
instance : MonadLift Result Block := ⟨run⟩
def back {α} : Block α → Result α | .ok a => .ok a | .error _ => .fail .panic

instance : moulin_unaided.Ext where
  hash := 0
  g := 0
  prf := 0
  shake256 := 0
  shake128 := 0
  ext_kem_public seed := kemKey (array _ (ofSlice seed))
  ext_encapsulate key coins := back do return (← encapsulate key coins).map fun (c, s) => (c, vec (ofArray s))
  ext_decapsulate seed c := .ok ((decapsulate (array _ (ofSlice seed)) (ofSlice c)).map fun s => vec (ofArray s))

abbrev Vec := alloc.vec.Vec
abbrev modP := field.Fp.Insts.Moulin_coreFieldScalar
abbrev modQ := field.Fq.Insts.Moulin_coreFieldScalar
abbrev add := field.Fp.Insts.CoreOpsArithAddFpFp.add
abbrev mul := field.Fp.Insts.CoreOpsArithMulFpFp.mul
/-- This many uniform values of a stream. -/
def uniform {F} (inst : field.Scalar F) (s : hash.Stream) (count : Nat) : Block (Array F) := do
  let mut s := s
  let mut out := Array.mkEmpty count
  for _ in [0:count] do
    let (x, next) ← hash.Stream.value inst s
    s := next
    out := out.push x
  return out
def ofArr {α} (a : Array α) : Vec α := vecOf a.toList

/-! ## The plain engine -/
structure Plain where
  setting : engine.Setting
  values : Array field.Fp
  holds : Bool
def plain : engine.Engine Plain where
  sealedSealedInst := {}
  fields step layout parties := match step with
    | .Upload => back do let r ← layout.fresh; return vecOf [← wire.Field.values (usize (r.end.val - r.start.val))]
    | .Multiply => back do return vecOf [← engine.products_field layout parties (← pack.Vector.values 16384#usize)]
    | _ => .ok (vecOf [])
  upload _ setting draws := back do
    let r ← setting.layout.fresh
    let shares := ofArr (← uniform modP (← draws.stream (toStr "upload") 0#u16) (r.end.val - r.start.val))
    return (⟨setting, #[], false⟩, vecOf [← pack.write_values modP shares.deref], shares)
  joint_key self landed field _ _ := back do
    let mut values := (← landed.values modP field).val.toArray
    for p in [0:(← layout.Layout.impl.pairs self.setting.layout).val] do
      let pair := (← self.setting.layout.pair (usize p)).val.map (16384 * ·.val)
      for c in [0:16384] do
        values := values.push (← mul values[pair[0]! + c]! values[pair[1]! + c]!)
    return (vecOf [], { self with values })
  multiply self _ _ _ _ draws := back do
    let r ← self.setting.layout.products
    let mut fresh ← draws.stream (toStr "products") 0#u16
    let mut sent := #[]
    let mut held := #[]
    for place in [r.start.val:r.end.val] do
      let mut mask := field.Fp.ZERO
      unless ← layout.Layout.impl.shown self.setting.layout (usize place) do
        let (x, next) ← hash.Stream.value modP fresh
        mask := x
        fresh := next
      sent := sent.push (← add (if self.setting.place.val = 0 then self.values[place]! else field.Fp.ZERO) mask)
      held := held.push (← field.Fp.Insts.CoreOpsArithNegFp.neg mask)
    return (.Ok (vecOf [← pack.write_values modP (ofArr sent).deref], ofArr held), self)
  slots _ sums := back do return ofArr (← sums.val.toArray.mapM fun x => run (field.Fp.reduce x))
  projected self _ _ := .ok (.Ok (), self)
  commit self _ toss program _ := back do
    let mut holds := true
    for lane in [0:engine.params.LANES.val] do
      let (weights, total) ← engine.openings.weigh toss program (usize lane)
      let mut sum := field.Fp.ZERO
      for i in [0:weights.len.val] do sum ← add sum (← mul (← weights.index_usize (usize i)) self.values[i]!)
      holds := holds && sum.val == total.val
    return (.Ok (vecOf []), { self with holds })
  respond self _ _ _ := .ok (.Ok (vecOf []), self)
  check self _ _ _ := error.check .Openings self.holds

/-! ## Lines -/
structure Sheet where
  flip : String
  lines : Array String := #[]
abbrev Write := StateT Sheet (ExceptT String IO)
def block {α} : Block α → Write α | .ok a => pure a | .error e => throw e
def get! {α} (r : Result α) : Write α := block (run r)
def emit (line : String) : Write Unit := do
  (← IO.getStderr).putStrLn s!"{← IO.monoMsNow} {line}"
  modify fun s => { s with lines := s.lines.push line }
/-- The input of this name, with its first bit changed if the control names it. -/
def named (label : String) (b : ByteArray) : Write ByteArray := do
  return if label = (← get).flip then b.set! 0 (b[0]! ^^^ 1) else b
def sha3 (b : Slice U8) : Write String := block do
  let s ← (← (← moulin_core_hash.hash.Sponge.new 136#usize).absorb b).finish 6#u8
  return hex ((ofVec (← s.refill).held).extract 0 32)
def put (label : String) (b : Slice U8) : Write Unit := do emit s!"{label}: {b.len.val} {← sha3 b}"
def le (n width : Nat) : ByteArray := ⟨Array.ofFn (n := width) fun i => (n / 256 ^ i.val).toUInt8⟩
def tape (label : String) : Result hash.Stream := hash.shake 136#usize (sliceOf [slice label.toUTF8])
def taped (label : String) (n : Nat) : Write ByteArray := do
  named label (ofSlice (← block do (← tape label).fill (slice ⟨.replicate n 0⟩)).2)

/-- Numbers as bytes, low byte first. -/
def packed (width : Nat) (l : Array Nat) : Slice U8 :=
  (ofArr (l.flatMap fun n => .ofFn (n := width) fun i => byte (n / 256 ^ i.val).toUInt8)).deref
abbrev eighteen := moulin_block.suite.Eighteen.Insts.Moulin_blockSuiteSuite

/-! ## The layout and the maps -/
section Single
open moulin_block
def layoutLines (pl : placement.Placement) : Write Unit := do
  let l := pl.layout
  emit s!"counts: {l.ciphertexts.val} {l.pairs.len.val} {(← get! l.shown_count).val}"
  put "pairs" (packed 2 (l.pairs.val.flatMap fun p => p.val.map (·.val)).toArray)
  put "opened" (packed 4 ((← get! l.shown_ranges).val.flatMap fun r => [r.start.val, r.end.val]).toArray)
  let (copies, met) ← get! (placement.Placement.impl.copies pl)
  put "copy slots" (packed 4 (copies.val.map (·.val)).toArray)
  put "copy entries" (packed 4 (met.val.map (·.val)).toArray)
  let p ← get! (program.Program.public l)
  let (entry, p) ← get! (pl.entry_masks p)
  let (last, p) ← get! (pl.last_signs p)
  let (macs, p) ← get! (pl.mac_masks p)
  let (sources, p) ← get! (pl.line_sources p)
  let (bits, p) ← get! (pl.attempt_bits p 237#usize 0#usize 764#usize)
  let (squares, p) ← get! (pl.noise_masks p 237#usize)
  let [short, long] := entry.val | throw "entry masks"
  let [out, mix] := last.val | throw "last signs"
  for (label, ws) in [("masks of MACs", macs), ("sources of lines", sources), ("masks of short", short), ("masks of long", long),
      ("sources of out", out), ("masks of mix", mix), ("bits of attempt 237", bits), ("square masks of attempt 237", squares)] do
    put label (packed 4 (← (Array.range ws.len.val).mapM fun i => (·.val) <$> get! (p.at ws (usize i))))
  put "places of rows" (packed 4 (← (← get! pl.rows).val.flatMapM fun set => do
    return [(← get! (set.place 0#usize 0#usize)).val, (← get! (set.place (usize (set.rows.val - 1)) 0#usize)).val]).toArray)
/-- This many values of a tape. The control flips the lowest bit of the first. -/
def valuesOf (label : String) (count : Nat) : Write (Slice field.Fp) := do
  let v ← block do uniform modP (← tape label) count
  return (ofArr (if label = (← get).flip then v.modify 0 fun x => word (x.val ^^^ 1) else v)).deref
def mapLines {L} (label : String) (I : program.outside.Linear L) (m : L) (inputs outputs : Nat) : Write Unit := do
  let x ← valuesOf "inputs" inputs
  put label (← block do pack.write_values modP (alloc.vec.Vec.deref (← I.apply m x))).deref
  let y ← valuesOf "weights" outputs
  put s!"{label} transposed" (← block do pack.write_values modP (← I.transpose m y).deref).deref
def single : Write Unit := do
  let d ← get! eighteen.PROFILE
  layoutLines (← get! (placement.Placement.new d (← get! eighteen.STACKS)))
  let toss ← get! (toss.Coin.on (array _ (← taped "sid" 64)) 1#u16 (array _ (← taped "total" 64)))
  let lines ← get! (maps.Lines.new d toss)
  put "public signs" lines.public.deref
  let count ← get! (moulin_lines.layout.Profile.lines d)
  mapLines "sums" maps.Lines.Insts.Moulin_mpcProgramOutsideLinear lines (← get! (moulin_lines.layout.Profile.outer d)).val (2 * count.val)
  mapLines "mixer" maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear (← get! (maps.Mixer.new d)) count.val
    (← get! (moulin_lines.layout.Profile.coordinates d)).val
end Single

/-! ## Whole runs -/
def seed (run purpose : String) (party counter : Nat) : Write (Std.Array U8 64#usize) := do
  let input := "harness/seed".toUTF8 ++ le counter 8 ++ s!"{run}/{purpose}/{party}".toUTF8
  let s ← get! (hash.shake 136#usize (sliceOf [slice input]) >>= hash.Stream.bytes 64#usize)
  return array _ (← named s!"{purpose} {party}" (ofArray s.1))
def sent {T} : session.Step T → Option (Vec U8) | .Send y | .Last y | .Store _ y => some y | _ => none
/-- The lines of one delivery, for the parties with these indices. -/
def note (label : Option String) (step : Nat) (way : String) (l : List (Nat × Vec U8)) : Write Unit := do
  if let some x := label then for (i, y) in l do put s!"{x} step {step} {way} {i}" y.deref
/-- A session through its rounds, where place p reads the context c (p + 1) and the coordinator c 0. It writes the lines of each
step if it has a label, and ends with the first abort. -/
partial def carry {S C A B} (I : session.Session S C A B) (c : Nat → C) (label : Option String) (who : List Nat) (step : Nat)
    (co : session.Coordinator S) (ps : Array (session.Party S)) (messages : Array (Option (Vec U8))) (done : Array (Option A)) :
    ExceptT error.Abort Write (B × List A) := do
  let pass {α} : core.result.Result α error.Abort → ExceptT error.Abort Write α | .Ok a => pure a | .Err e => throw e
  let got {α} (r : Result α) : ExceptT error.Abort Write α := .lift (get! r)
  let stop {α} (why : String) : ExceptT error.Abort Write α := .lift (throw why)
  let mut co := co
  let mut messages := messages
  for place in (← got (co.owing I)).val do
    let some (some y) := messages[place.val]? | stop "a message is missing"
    messages := messages.set! place.val none
    let (r, next) ← got (co.take I place y.deref)
    pass r
    co := next
  let (r, co') ← got (co.close I (c 0))
  let turn ← pass r
  let replies ← turn.readers.val.mapM fun p => do return (p.val, ← got (turn.replies.to p))
  let index (l : List (Nat × Vec U8)) := l.map fun (p, y) => (who[p]!, y)
  .lift (note label step "to" (index replies))
  let mut ps := ps
  let mut done := done
  let mut now := []
  for (place, y) in replies do
    let some p := ps[place]? | stop "no such party"
    ps := ps.set! place ⟨none⟩
    let (r, next) ← got (p.round I (c (place + 1)) y.deref)
    let did ← pass r
    ps := ps.set! place next
    messages := messages.set! place (sent did)
    if let some m := sent did then now := now ++ [(place, m)]
    if let .Done a := did then done := done.set! place (some a)
  .lift (note label step "from" (index now))
  match turn.done with
  | some b => return (b, done.toList.reduceOption)
  | none => carry I c label who (if replies.isEmpty then step else step + 1) co' ps messages done
def sure {α ε} (what : String) : core.result.Result α ε → Write α | .Ok a => pure a | .Err _ => throw s!"{what} refused"
def begin {S C A B} (I : session.Session S C A B) (c : Nat → C) (label : Option String) (who : List Nat) (task : Vec U8)
    (co : session.Coordinator S) (started : List (session.Party S × Vec U8)) : Write (Except error.Abort (B × List A)) := do
  note label 0 "to" (who.map (·, task))
  note label 0 "from" (who.zip (started.map (·.2)))
  (carry I c label who 1 co (started.map (·.1)).toArray (started.map (some ·.2)).toArray (started.map fun _ => none).toArray).run
open moulin_unaided in
partial def keygen {E} (I : engine.Engine E) (run : String) (c : crs.Crs) (ids : List committee.Identity) (com : committee.Committee) (number : Nat) :
    Write (share.GroupKey × List share.Share) := do
  let (co, task) ← sure "keygen" (← get! (keygen.Keygen.coordinator I com))
  let started ← ids.zipIdx.mapM fun (id, i) => do
    sure "keygen" (← get! (keygen.Keygen.party I c id com task.deref (← seed run "keygen" i number)))
  match ← begin (keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey I) (fun _ => c) none (List.range' 1 ids.length) task co started with
  | .ok r => return r
  | .error e => if (← get! e.by_chance) && number < 8 then keygen I run c ids com (number + 1) else throw "key generation ended"
open moulin_unaided in
/-- A key of 2 of 3 on the plain engine, a block on the signers 1 and 3, and a request on the last eight attempts. -/
def whole {E} (J : engine.long.Serves E) (set : Nat) : Write Unit := do
  let (run, signers) := ("vectors", [1, 3])
  let ids ← (List.range 3).mapM fun i => do get! (committee.Identity.new (← seed run "identity" i 0))
  let keys ← ids.mapM fun id => do return vec (ofSlice (← get! id.public_key))
  let some com ← get! (committee.Committee.new 2#u8 (byte set.toUInt8) (sliceOf keys) (.repeat _ 0#u8) 0#u64) | throw "committee"
  let (r, c) ← block do moulin_mpc.crs.Crs.Insts.Moulin_unaidedPreparePrepare.prepare_keygen (← crs.Crs.new) com
  sure "prepare" r
  let (key, shares) ← keygen plain run c ids com 0
  for s in shares do put s!"share {s.index.val}" (← get! s.write).deref
  let S := sliceOf (signers.map (byte ·.toUInt8))
  let (r, t) ← block do moulin_block.tables.Tables.prepare eighteen (← moulin_block.tables.Tables.new eighteen c) com key S
  sure "prepare" r
  let (co, task) ← sure "block" (← get! (moulin_block.block.Block.coordinator J eighteen t com key S))
  let started ← signers.mapM fun i => do
    let (some id, some s) := (ids[i - 1]?, shares[i - 1]?) | throw "no such party"
    sure "block" (← get! (moulin_block.block.Block.party J eighteen t id s task.deref (← seed run "block" (i - 1) 3)))
  let .ok (pc, ps) ← begin (moulin_block.block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared J eighteen) (fun _ => t)
    (some "Offline") signers task co started | throw "the block ended"
  let left := (← get! pc.left).val
  emit s!"void: {(List.range 238).filter (· ∉ left.map (·.val))}"
  let text := slice (← named "message" ⟨.replicate 8 0⟩)
  let some message ← get! (sign.formatted (slice .empty) text) | throw "format"
  let (r, pc) ← get! (pc.request (sliceOf (left.drop (left.length - 8))) message.deref)
  let (co, request) ← sure "request" r
  let some own := shares.head? | throw "no share"
  let file ← get! own.key_file
  let asked ← ps.mapM fun s => get! (s.sign file.deref request.deref message.deref)
  let held := pc :: asked.map (·.2)
  let .ok (signatures, _) ← begin sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8 (held.getD · pc) (some "Online")
    signers request co (← asked.mapM fun s => sure "sign" s.1) | throw "the request ended"
  let pk := slice (ofArray (← get! key.public_key))
  for s in signatures.val do
    unless ← get! (mldsa.verify.verify .MlDsa65 pk (slice .empty) text s.deref) do throw "Verify refused"
  put "signatures" (ofArr (signatures.val.foldl (fun a y => a ++ y.val.toArray) #[])).deref
  IO.println s!"{signatures.val.length} signatures verified"

def main (args : List String) : IO UInt32 := do
  let folder :: part :: flip := args | throw (.userError "FOLDER PART [INPUT]")
  let play : Write Unit := match part with
    | "block" => single
    | "run" => whole ⟨plain⟩ 5
    | "wide-run" => whole ⟨plain⟩ 6
    | _ => whole engine.long.lattice.Lattice.Insts.Moulin_mpcEngineLongServes 5
  let want ← IO.FS.lines s!"{folder}/{part}.txt"
  let start ← IO.monoMsNow
  match ← (play.run ⟨" ".intercalate flip, #[]⟩).run with
  | .error e => IO.println s!"stopped: {e}"; return 1
  | .ok (_, s) =>
    let differ := (want.zip s.lines).toList.filter fun (a, b) => a ≠ b
    let names := differ.take 3 |>.map fun (a, _) => (a.splitOn ":").headD ""
    IO.println s!"lines {want.size} given {s.lines.size} differ {differ.length} {names} ms {(← IO.monoMsNow) - start}"
    return if differ.isEmpty ∧ want.size = s.lines.size then 0 else 1
