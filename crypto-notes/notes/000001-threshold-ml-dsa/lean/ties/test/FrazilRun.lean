import Aes256
import RimeKem
import Rust.FrazilRun.Funs
/-! The translated crate frazil, over those of seed-engine, moulin-core, clmul and mldsa, on the files runs.txt, late.txt,
sealed.txt, levers.txt and coverings.txt of code/frazil/vectors: key generation (for sealed keys and in coverings.txt after a
set-up, and for fixed signers with a second set-up and a move), batches, Commit and signatures. The kid (where the file has one), the
signatures and the hash of all messages must agree, and the translated verifier must accept. After each reply the run also tests the
premises on the engine that Refine/Frazil/Statement/Batch, Keygen and Second name, in the forms written here, on the true reply
and, before the last, on one with a changed bit. In a batch under fixed signers it tests the shapes of what a signer holds at the pass
instead. Arguments: the vector file, the form (Three or Two), T, N, f, the form of long streams (aes or keccak), short or long with the
options behind hyphens (late, all or named for guards, a number for levers, run for the runs of coverings.txt), and, as a control, the
name of a seed whose first bit flips. -/
open Aeneas Aeneas.Std Replay frazil
open seed_engine (Abort keys.Keys keys.Long keys.Terms)
open seed_engine.family (Family)
open seed_engine.program (Plan Wire Public Node)
open seed_engine.setup (Setup)
open seed_engine.store (Data)
open frazil.party (Party Approval)
open frazil.coordinator (Coordinator Turn)
open frazil.profile (Profile)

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

abbrev Vec := alloc.vec.Vec
abbrev Engine := seed_engine.run.Run
/-- Calls of one party. -/
abbrev E := Except String
instance : MonadLift Result E := ⟨run⟩
def passed {α} (what : String) : core.result.Result α Abort → E α | .Ok a => pure a | .Err _ => throw s!"{what} refused"
def need (what : String) (c : Bool) : E Unit := if c then pure () else throw s!"premise fails: {what}"
def item {α} (v : Vec α) (i : Nat) : Option α := v.slice[i]?
def q := 8380417
def P := 60392640 * q + 1

/-! ## The premises on a batch -/
def numbers (v : Vec Data) (i : Usize) : List Nat := match item v i.val with | some (.Wide x) => x.val.map (·.val) | _ => []
def packed (v : Vec Data) (i : Usize) : Nat := match item v i.val with | some (.Words x) => x.len.val | _ => 0
def isGiven (x : Node) : Bool := x.op matches .Given
def ready (G : Plan) (w : Wire) : Option Nat := (item G.nodes w.val).map (·.ready.val)
/-- The numbers of a profile and an order that the premises read. -/
structure Sizes where (n m slots cells bits attempts kits : Nat) (folds three adders : Bool)
def sizes (p : Profile) (o : items.Order) : E Sizes := do
  return ⟨p.n.val, (← p.small).m.val, p.slots.val, (← p.cells).val, (← p.ring 0#usize).val, o.attempts.val, (← o.made_kits p).val, ← p.folds,
    p.form matches .Three, p.levers.val.testBit 2 && !o.short⟩
def Sizes.inSlot (z : Sizes) (count s : Nat) := (count + z.slots - 1 - s) / z.slots
def places (a : Nat) := if a = 0 then 1280 else 1536
def ofNonces (l : batch.Nonces) (a : Nat) : List batch.Lift := (l.lifts.val[a]?.map (·.val)).getD []
def piecesOf (l : batch.Nonces) (a : Nat) : List Wire := (l.added.val[a]?.map (·.pieces.val)).getD []
def shownOf (l : batch.Nonces) (a : Nat) : List Public := (l.added.val[a]?.map (·.shown.val)).getD []
def ofKits (l : batch.Kits) : List batch.Lift := l.circle.val ++ l.low.val
def givenAs (G : Plan) (w : Wire) (bits : Option Nat) (count : Nat) : Bool := (item G.nodes w.val).any fun x =>
  isGiven x && x.count.val == count && match x.ring, bits with | .Z n, some b => n.val == b | .Large, none => true | _, _ => false
def laid (z : Sizes) (L : batch.Layout) (G : Plan) : E Unit := do
  need "Shaped" (L.nonces.len.val == min z.slots z.attempts && L.kits.len.val == min z.slots z.kits &&
    L.gammas.len.val == (if z.three then 0 else z.attempts) &&
    L.nonces.val.all (fun l => z.adders || (ofNonces l 0).length == 5 && (ofNonces l 1).length == 6) &&
    L.nonces.val.all (fun l => [0, 1].all fun a => (shownOf l a).length == (if z.adders then 5 + a else 0) &&
      (piecesOf l a).length == if z.adders then (5 + a) * z.n else 0) &&
    L.kits.val.all fun l => l.circle.len.val == 22 && l.low.len.val ≤ 22 && l.verdicts.len.val == z.cells)
  need "Laid.nonces" (L.nonces.val.zipIdx.all fun (l, s) => givenAs G l.x z.bits (2816 * z.inSlot z.attempts s) &&
    givenAs G l.key z.bits 2816 && givenAs G l.minus z.bits (256 * z.inSlot z.attempts s))
  need "Laid.kits" (L.kits.val.zipIdx.all fun (l, s) => givenAs G l.covered (some 22) (z.inSlot z.kits s))
  need "Laid.gammas" (L.gammas.val.all fun g => givenAs G g.1 none 128)
  need "Laid.lifts" (((L.nonces.val.flatMap fun l => ofNonces l 0 ++ ofNonces l 1) ++ L.kits.val.flatMap ofKits).all fun l =>
    (item G.nodes l.drawn.val).any (!isGiven ·) && (l.square.toList ++ l.kept.toList).all (·.val < G.publics.len.val))
  need "Laid.added" (L.nonces.val.all fun l => [0, 1].all fun a => (shownOf l a).all (·.val < G.publics.len.val))
  need "Laid.level" (L.nonces.val.all fun l => L.nonces.val.all fun l' => ready G l.x == ready G l'.x)
  for n in List.range 70 ++ [2 ^ 64 - 1] do
    need "Laid.held" ((← G.held (usize n)).val == if z.folds then max n (if 0 < z.kits then 22 else z.bits) else n)
def holds (r : Engine) (m count : Nat) (l : batch.Lift) : Bool := (numbers r.store.points l.drawn).length == m * count &&
  l.square.all (fun s => (numbers r.store.publics s).length == count) && l.kept.all fun e => count ≤ 64 * packed r.store.publics e
def took (z : Sizes) (L : batch.Layout) (r : Engine) : E Unit := do
  need "Took.ready" (r.stage matches .Ready && r.small.m.val == z.m)
  need "Took.loose" r.firm.isNone
  need "Took.room" (r.store.points.len == r.plan.nodes.len && r.store.publics.len == r.plan.publics.len)
  need "Took.nonces" (L.nonces.val.zipIdx.all fun (l, s) => ready r.plan l.x != r.done.val ||
    [0, 1].all fun a => (ofNonces l a).all (holds r z.m (places a * z.inSlot z.attempts s)))
  need "Took.kits" (L.kits.val.zipIdx.all fun (l, s) => ready r.plan l.covered != r.done.val || (ofKits l).all (holds r z.m (z.inSlot z.kits s)))
  need "Took.added" (L.nonces.val.zipIdx.all fun (l, s) => ready r.plan l.x != r.done.val || [0, 1].all fun a =>
    let count := places a * z.inSlot z.attempts s
    (shownOf l a).all (count ≤ 64 * packed r.store.publics ·) &&
      (piecesOf l a).zipIdx.all fun (u, c) => c % z.n == r.me.val || count ≤ 64 * packed r.store.values u)
def sized (n m : Nat) (l : List Nat) : Bool := l.length == n && l.all (· < m)
def ended (z : Sizes) (B : batch.Batch) (r : Engine) : E Unit := do
  let L := B.layout
  need "Passed.nonces" (L.nonces.val.zipIdx.all fun (l, s) => sized (256 * z.inSlot z.attempts s) (2 ^ z.bits) (numbers r.store.publics l.shown))
  need "Passed.gammas" (L.gammas.val.all fun g => sized 128 P (numbers r.store.publics g.2))
  need "Passed.kits" (L.kits.val.zipIdx.all fun (l, s) => sized (z.inSlot z.kits s) (2 ^ 22) (numbers r.store.publics l.shown) &&
    l.verdicts.val.all fun w => packed r.store.points w == z.m * ((z.inSlot z.kits s + 63) / 64))
  need "Formed" (B.x.val.len == L.nonces.len && B.x.val.val.zipIdx.all fun (x, s) =>
    [0, 1].all fun a => x.val[a]?.any (·.len.val == z.m * (places a * z.inSlot z.attempts s)))
/-- FitMade of Statement/Items, under fixed signers. -/
def fitMade (p : Profile) (j : Nat) (x : items.Made) : E Unit := do
  let z ← sizes p x.order
  let two (n : Nat) := if z.three then 0 else n
  let (M, m₀) := ((← p.primes).val.foldl (· * ·.val) 1, (← p.modulus).val)
  let bundles := (← p.bundles).val
  need "FitMade.order" (← x.order.fits p)
  need "FitMade.counts" (x.nonces.len.val == z.attempts && x.attempts.len.val == z.attempts && x.kits.len.val == z.kits)
  for (y, a) in x.nonces.val.zipIdx do
    let garbles := (← p.garblers x.order.turn (usize a)).val.testBit j
    need "FitMade.nonces" (y.slot.val == a % z.slots && sized 1280 q (y.mask.val.map (·.val)) &&
      sized (if garbles then two 52 else 0) M (y.own.val.map (·.val)) &&
      [0, 1].all fun i => y.x.val[i]?.any fun v => sized (z.m * places i) (2 ^ (z.bits - i)) (v.val.map (·.val)))
  need "FitMade.attempts" (x.attempts.val.all fun y => sized bundles q (y.packed.val.map (·.val)) && sized 256 m₀ (y.u.val.map (·.val)) &&
    sized (two 128) M (y.gamma.val.map (·.val)) && sized (two (52 * (p.cheaters.val + 1))) M (y.labels.val.map (·.val)))
  need "FitMade.kits" (x.kits.val.zipIdx.all fun (y, a) => y.slot.val == a % z.slots && y.mask.val < m₀ &&
    sized z.cells (2 ^ z.m) (y.bits.val.map (·.val)))
  need "FitMade.steps" (sized (two (52 * z.n)) M (x.steps.val.map (·.val)) && sized (two 52) M (x.own_step.val.map (·.val)))
/-- The reply with one bit changed, at a place that n picks. -/
def changed (reply : Slice U8) (n : Nat) : Slice U8 :=
  let b := ofSlice reply
  let i := n * 2654435761 % (8 * b.size)
  slice (b.set! (i / 8) (b[i / 8]! ^^^ (1 <<< (i % 8).toUInt8)))
/-- The premises of Batch.Steps and Batch.Finishes on the state of a party and the reply. On a changed reply the step must return, and
the premises must hold if the engine takes it. Under fixed signers these two claims do not apply. There the step must return, and a signer
must meet the premises of Holder.Rounds on Commit. No claim gives FitMade there. -/
def watch (x : Party) (last : Bool) (reply : Slice U8) : E Unit := do
  let some B := x.work | throw "no batch"
  let sh := x.signer.share
  if ← sh.group.profile.fixed then
    if !last then discard (x.step (changed reply (32 * B.run.done.val + sh.me.val + 1)) : E _)
    else if sh.group.profile.signers.val.testBit sh.me.val then
      need "the number of the second keys" (x.signer.second.any (·.1.me == sh.me))
      fitMade sh.group.profile sh.me.val (← passed "finish" (← B.finish sh reply))
    return
  let z ← sizes x.signer.share.group.profile B.order
  if last then ended z B (← B.run.finish reply).2 else
    let (a, r) ← B.run.take x.signer.keys reply
    passed "take" a
    need "the number of the holder" (r.me == x.signer.share.me)
    if r.done.val = 0 then laid z B.layout r.plan
    took z B.layout r
    let other := changed reply (32 * r.done.val + x.signer.share.me.val + 1)
    if let (.Ok _, r) ← B.run.take x.signer.keys other then took z B.layout r
    discard (x.step other : E _)

/-! ## The premises on key generation -/
def shape (d : Nat) : Nat × Nat := [(9, 0), (9, 6), (5, 6), (3, 6), (2, 6), (2, 6), (49, 4), (25, 4), (13, 4), (7, 4), (4, 4)].getD d (2, 4)
def formCount (d : Nat) := (shape d).2 * (2 * ((shape d).1 / 2) - 1)
section
variable (n : Nat) (l : keygen.Layout)
def inPieces {α} (total : Nat) (parts : List α) : List (α × Nat) := parts.mapIdx fun k w => (w, total * (k + 1) / n - total * k / n)
def keptAt (d : Nat) : Option Wire :=
  if 2 ≤ d ∧ d ≤ 4 then l.picks.val[d - 2]?.map (·.2) else if 7 ≤ d ∧ d ≤ 11 then l.tests.val[d - 7]?.map (·.2) else none
def factorsAt (d : Nat) : List Wire :=
  ((if 1 ≤ d ∧ d ≤ 3 then l.picks.val[d - 1]?.map (·.1) else if d = 4 then some l.picked.1
    else if 6 ≤ d ∧ d ≤ 11 then l.tests.val[d - 6]?.map (·.1) else none).map (·.val)).getD []
def reads (d : Nat) : List (Wire × Nat) := (keptAt l d).toList.map (·, formCount (d - 1)) ++ match d with
  | 1 => [(l.bits.1, 134)]
  | 2 => inPieces n 5632 (l.trits.val.map (·.1)) ++ inPieces n 5632 (l.trits.val.map (·.2.1))
  | 3 => [(l.gamma.2, 128)]
  | 5 => [(l.gamma.2, 128), (l.spread.2, 1)]
  | 12 => (l.tests.val[5]?.map (·.2, 4)).toList
  | _ => []
def sees : Nat → List (Public × Nat)
  | 1 => [(l.bits.2, 134)]
  | 2 => inPieces n 5632 (l.trits.val.map (·.2.2))
  | 3 => inPieces n 2816 (l.moved.val.map (·.2))
  | 5 => [(l.picked.2, 6)]
  | 6 | 12 => [(l.masked.2, 2)]
  | 13 => [(l.verdict.2, 1)]
  | _ => []
def gives (d : Nat) : List (Wire × Nat) := (factorsAt l d).map (·, formCount d) ++ match d with
  | 2 => inPieces n 2816 (l.moved.val.map (·.1)) ++ l.gamma.1.val.zip [2816, 2816, 128]
  | 3 => l.spread.1.val.zip [256, 1]
  | 5 => [(l.masked.1, 2)]
  | 12 => l.verdict.1.val.zip [1, 1]
  | 14 => inPieces n 1536 (l.t.val.map (·.1))
  | _ => []
def has (r : Engine) (x : Wire × Nat) : Bool := sized x.2 P (numbers r.store.points x.1) && (item r.plan.nodes x.1.val).all (!isGiven ·)
def hasT (v : Vec Data) : Bool := l.t.val.all (·.2.val < v.len.val) &&
  sized 1536 q (l.t.val.flatMap fun x => match item v x.2.val with | some (.Residues y) => y.val.map (·.val) | _ => [])
def serves (r : Engine) : E Unit := do
  let d := r.done.val
  need s!"Serves.reads {d}" ((reads n l d).all (has r))
  need s!"Serves.sees {d}" ((sees n l d).all fun x => sized x.2 P (numbers r.store.publics x.1))
  need s!"Serves.gives {d}" ((gives n l d).all fun x => (r.stage matches .Ready | .Prepared) && x.1.val < r.store.points.len.val &&
    (item r.plan.nodes x.1.val).any fun y => (if d = 14 then y.ring matches .Residue else y.ring matches .Large) && isGiven y &&
      y.count.val == x.2 && d ≤ y.ready.val)
  need "HasRho" (d != 14 || 4 ≤ packed r.store.publics l.rho)
end
def watchKeys (K : keygen.Keygen) (k : keys.Keys) (last : Bool) (reply : Slice U8) : E Unit := do
  let some r₀ := K.run | return
  if last then
    let (_, r) ← r₀.finish reply
    need "Ends" (4 ≤ packed r.store.publics K.layout.rho && hasT K.layout r.store.publics && has r (K.layout.gamma.2, 128))
  else
    let (a, r) ← r₀.take k reply
    passed "take" a
    serves K.profile.n.val K.layout r
    let other := changed reply (32 * r.done.val + k.me.val + 1)
    if let (.Ok _, r) ← r₀.take k other then serves K.profile.n.val K.layout r
    discard (K.step k other : E _)

/-! ## The premises on keys and on a move -/
def seeded (p : Profile) (k : keys.Keys) : E Unit := do
  let (n, count) := (k.terms.n.val, k.sets.len.val)
  need "Seeded" ((← k.terms.valid) && k.me.val < n && k.seeds.len.val == count && count ≤ 2 ^ 22 &&
    k.sets.val.all (fun U => U.val < 2 ^ n && !U.val.testBit k.me.val) &&
    (k.tag.signed.len.val == 0 || sized count (2 ^ n) (k.tag.signed.val.map (·.val))))
  need "Serves" (k.terms.n == p.n && k.terms.f == p.f && k.terms.slots == p.slots)
def accepts (r : Engine) (large : Bool) (w : Wire) (count : Nat) : Bool := (r.stage matches .Ready | .Prepared) &&
  w.val < r.store.points.len.val && (item r.plan.nodes w.val).any fun y => (if large then y.ring matches .Large else y.ring matches .Residue) &&
    isGiven y && y.count.val == count && r.done.val ≤ y.ready.val
/-- The premises of Second.Steps and Second.Finishes on the layout, the masks and the run. The replies stand from round 1 on. -/
def watchMove (A : fixed.Mover) (sh : key.Share) (k : keys.Keys × keys.Keys) (last : Bool) (reply : Slice U8) : E Unit := do
  let some r₀ := A.run | return
  let (p, l) := (sh.group.profile, A.layout)
  let (three, signs) : Bool × Bool := (p.form matches .Three, A.names.signers.val.testBit sh.me.val)
  let (pieces, other) := (inPieces p.n.val 1280 l.key.val, changed reply (32 * r₀.done.val + sh.me.val + 1))
  let replied (r : Engine) := need "Replied" (l.gamma.all (fun g => sized 128 P (numbers r.store.publics g.2)) &&
    pieces.all fun ((_, u), count) => match item r.store.publics u.val with
      | some (.Residues y) => sized count q (y.val.map (·.val))
      | _ => false)
  need "Second.Laid" (l.key.len == p.n && l.gamma.isSome == three)
  if last then
    let (a, r) ← r₀.finish reply
    discard (passed "finish" a)
    need "Masked" (A.masks.any fun x => sized ((1 + if signs then p.t.val - p.cheaters.val else 0) * 1280) q (x.long.val.val.map (·.val)) &&
      sized (if three then if signs then 256 else 128 else 0) P (x.large.val.val.map (·.val)))
    replied r
    discard (A.finish sh k other : E _)
  else
    let taken (r : Engine) := if r.done.val ≠ 0 then replied r else
      need "Accepts" (pieces.all (fun ((w, _), count) => accepts r false w count) && l.gamma.all fun g => accepts r true g.1 128)
    let (a, r) ← r₀.take k.1 reply
    passed "take" a
    taken r
    if let (.Ok _, r) ← r₀.take k.1 other then taken r
    discard (A.step sh k other : E _)

/-! ## Seeds and the hash of all messages, as in the crate harness -/
def le (n width : Nat) : ByteArray := ⟨.ofFn (n := width) fun i => (n / 256 ^ i.val).toUInt8⟩
def squeezed (x : mldsa.keccak.Xof) (n : Nat) : E ByteArray := do return ofSlice (← (← x.finish).squeeze (slice ⟨.replicate n 0⟩)).2
def digest (b : ByteArray) (n : Nat) : E ByteArray := do squeezed (← (← mldsa.keccak.Xof.shake256).absorb (slice b)) n
def seed (flip : String) (n : Usize) (purpose : String) (j counter : Nat) : E (Std.Array U8 n) := do
  let b ← digest ("harness/seed".toUTF8 ++ le counter 8 ++ s!"vectors/{purpose}/{j}".toUTF8) n.val
  return array _ (if s!"{purpose} {j}" = flip then b.set! 0 (b[0]! ^^^ 1) else b)
structure Meter where
  hash : mldsa.keccak.Xof
  flip : String
  phase : Nat := 0
  step : Nat := 0
abbrev M := StateT Meter Play
def doing {α} (x : E α) : M α := match x with | .ok a => pure a | .error e => throw e
instance : MonadLift E M := ⟨doing⟩
def called {α} (x : Result α) : M α := doing (run x)
def begin (phase : Nat) : M Unit := modify ({ · with phase, step := 0 })
def note (reply : Bool) (j : Nat) (m : Slice U8) : M Unit := do
  let s ← get
  let head := ⟨#[s.phase.toUInt8, reply.toUInt8]⟩ ++ le s.step 8 ++ le j 8 ++ le m.len.val 8
  set { s with hash := ← doing do (← s.hash.absorb (slice head)).absorb m }
/-- A delivery to the listed parties, which work side by side, and their replies if these are sent. -/
def round {σ α} (sent : α → Option (Vec U8)) (jobs : List (Nat × σ × Vec U8)) (f : Nat → σ → Slice U8 → E α) : M (List α) := do
  IO.eprintln s!"{(← IO.monoMsNow) / 1000} phase {(← get).phase} step {(← get).step}"
  for (j, _, m) in jobs do note false j m.deref
  let tasks := jobs.map fun (j, s, m) => (j, Task.spawn (prio := .dedicated) fun _ => f j s m.deref)
  let done ← tasks.mapM fun (j, t) => do
    let a ← doing t.get
    if let some m := sent a then note true j m.deref
    return a
  modify fun s => { s with step := s.step + 1 }
  return done
def turn {α σ} (what : String) (r : Result (core.result.Result α Abort × σ)) : E (α × σ) := do
  let (a, s) ← r
  return (← passed what a, s)
def each {σ} (states : List σ) (told : List (Vec U8)) : List (Nat × σ × Vec U8) := (states.zip told).mapIdx fun j x => (j, x)

/-! ## The runs -/
/-- A sealed set-up on ML-KEM keys. Each holder stores its keys, reads them, and reads them again in a new process. -/
partial def setUp (terms : keys.Terms) (secret : List (Std.Array U8 64#usize)) (kems : Slice (Vec U8)) : M (List keys.Keys) := do
  let flip := (← get).flip
  let start := seed_engine.sealed.Process.new (.repeat _ (byte 9))
  let rec go (n : Nat) (moves : List ((seed_engine.setup.Setup × Vec U8) × seed_engine.sealed.Process)) : M (List keys.Keys) := do
    let replies ← doing do passed "relay" (← seed_engine.setup.relay terms (usize n) (sliceOf (moves.map (·.1.2))))
    if n = seed_engine.setup.ROUNDS.val then
      round (fun _ => none) (each moves replies.val) fun _ ((s, _), process) m => do
        let (k, _) ← turn "load" (seed_engine.sealed.load (← (← passed "finish" (← s.finish m)).encode).val.deref process)
        (·.1) <$> turn "load" (seed_engine.sealed.load (← k.encode).val.deref (← start))
    else go (n + 1) (← round (some ·.1.2) (each moves replies.val) fun _ ((s, _), process) m => do return (← passed "step" (← s.step m), process))
  begin 0
  go 1 (← round (some ·.1.2) (each secret (secret.map fun _ => vecOf [])) fun j own _ => do
    turn "set-up" (seed_engine.setup.sealed.Setup.sealed terms (usize j) kems own (← seed flip _ "lasting" j 0, ← start) (← seed flip _ "set-up" j 0)))
/-- These rounds of a plain set-up, on all sets or on a family. -/
def relayed (terms : keys.Terms) (on : Option Family) : List Nat → List (Setup × Vec U8) → M (List keys.Keys)
  | [], _ => throw "no round"
  | n :: rest, moves => do
    let sent := sliceOf (moves.map (·.2))
    let replies ← doing do
      passed "relay" (← on.elim (seed_engine.setup.relay terms (usize n) sent) fun F => seed_engine.setup.relay_on (terms, F) (usize n) sent)
    if rest.isEmpty then round (fun _ => none) (each moves replies.val) fun _ (s, _) m => do passed "finish" (← s.finish m)
    else relayed terms on rest (← round (some ·.2) (each moves replies.val) fun _ (s, _) m => do passed "step" (← s.step m))
/-- A plain set-up on ML-KEM keys. -/
def setUpOn (terms : keys.Terms) (on : Option Family) (secret : List (Std.Array U8 64#usize)) (kems : Slice (Vec U8)) : M (List keys.Keys) := do
  let flip := (← get).flip
  begin 0
  relayed terms on [1, 2, 3, 4] (← round (some ·.2) (each secret (secret.map fun _ => vecOf [])) fun j own _ => do
    let fresh ← seed flip _ "set-up" j 0
    passed "set-up" (← on.elim (Setup.new terms (usize j) kems own fresh) fun F => Setup.on (terms, F) (usize j) kems own fresh))
/-- The second set-up and the move to the signers of F, from keys on the covering C. In the move each holder works on what it
has stored and read. -/
partial def moveTo (C F : Family) (shares : List key.Share) (all : List keys.Keys) : M (List Party × fixed.Names) := do
  let flip := (← get).flip
  let (s, k) ← given "holder" (shares.zip all).head?
  let second ← relayed k.terms F [1, 3, 4] (← round (some ·.2) (each all (all.map fun _ => vecOf [])) fun j k _ => do
    passed "second set-up" (← Setup.beside k F (← seed flip _ "second" j 0)))
  let read (on : Family) (k : keys.Keys) : E keys.Keys := do
    let k ← passed "stored keys" (← keys.Keys.decode_on on (← k.encode).val.deref)
    seeded s.group.profile k
    return k
  let own ← doing ((shares.zip (all.zip second)).mapM fun (s, k, l) => do
    return (← passed "stored share" (← key.Share.decode (← s.encode).val.deref), ← read C k, ← read F l))
  let rec go (host : fixed.Host) (moves : List (fixed.Mover × Vec U8)) : M (List Party × fixed.Names) := do
    let (replies, host) ← turn "host" (host.round (sliceOf (moves.map (·.2))))
    let jobs := each ((moves.map (·.1)).zip own) replies.val
    if ← doing (moves.allM fun x => (x.1.waits_for_verdict : E _)) then
      let parties ← round (fun _ => none) jobs fun _ (A, s, k) m => do
        watchMove A s k true m
        let x ← passed "finish" (← A.finish s k m)
        passed "for signers" (← Party.for_signers s k.1 k.2 (← passed "stored move" (← fixed.Moved.decode s (← x.encode).val.deref)))
      return (parties, ← given "names" (← called (fixed.Host.impl.names host)))
    go host (← round (some ·.2) jobs fun _ (A, s, k) m => do
      watchMove A s k false m
      let (out, A) ← turn "step" (A.step s k m)
      return (A, out))
  let host ← doing do passed "host" (← fixed.Host.new s.group k.terms F.signers (← given' second.head?).«name»)
  go host (← round (some ·.2) (each own (own.map fun _ => vecOf [])) fun j (s, k) _ => do
    passed "mover" (← fixed.Mover.new s k F (← seed flip _ "move" j 0)))
where given' {α} : Option α → E α | some a => pure a | none => throw "no holder"
/-- Key generation gives the shares, and the keys after their salts. It runs again if a step refuses the key in its test. -/
partial def generate (p : Profile) (all : List keys.Keys) (kems : Slice (Vec U8)) (number : Nat := 0) : M (List key.Share × List keys.Keys) := do
  let flip := (← get).flip
  let k ← given "keys" all.head?
  let first ← round (some ·.1.2) (each all (all.map fun _ => vecOf [])) fun j k _ => do
    let fresh ← seed flip _ "keygen" j number
    if k.«seal».isSome then turn "sealed" (keygen.Keygen.sealed p k kems fresh) else return (← passed "new" (← keygen.Keygen.new p k kems fresh), k)
  let all := first.map (·.2)
  let rec go (host : keygen.Host) (moves : List (keygen.Keygen × Vec U8)) : M (Option (List key.Share)) := do
    let (replies, host) ← turn "host" (host.round (sliceOf (moves.map (·.2))))
    let jobs := each ((moves.map (·.1)).zip all) replies.val
    if ← doing do (← given' moves.head?).1.waits_for_verdict then
      let some v := host.relay | throw "no relay"
      doing (need "HasT at the coordinator" (4 ≤ packed v.publics host.layout.rho && hasT host.layout v.publics))
      let g ← given "group" (← called (host.group))
      let shares ← round (fun _ => none) jobs fun j (K, k) m => do
        watchKeys K k true m
        passed "finish" (← K.finish k m (← seed flip _ "own" j number))
      doing (need "one group" (shares.all fun s => s.group.pk.val == g.pk.val && s.group.kid.val == g.kid.val))
      return shares
    let next ← round (·.map (·.2)) jobs fun _ (K, k) m => do
      watchKeys K k false m
      let (out, K) ← K.step k m
      if out matches .Err .Test then return none else return some (K, ← passed "step" out)
    (next.mapM id).elim (pure none) (go host)
  match ← go (← doing do passed "host" (← keygen.Host.new p k.terms k.«name»)) (first.map (·.1)) with
  | some shares => return (shares, all)
  | none => if number = 7 then throw "no key in eight tries" else IO.eprintln "the key fails its test"; generate p all kems (number + 1)
where given' {α} : Option α → E α | some a => pure a | none => throw "no holder"

/-- named is the set of fixed signers or of those that batches name, or 0. These alone take commitments. -/
structure World where (parties : List Party) (desk : Coordinator) (batches size named : Nat) (short : Bool)
partial def fill (w : World) : M World := do
  begin 1
  let (flip, number) := ((← get).flip, w.batches + 1)
  let order ← called (w.desk.order (usize w.size) w.short)
  let (asks, desk) ← called (w.desk.ask)
  let swap {α β} (x : α × β) := (x.2, x.1)
  let moves ← round (some ·.2) (each w.parties asks.val) fun j x m => do swap <$> turn "salt" (Party.impl.salt x (← seed flip _ "salt" j number) m)
  let (request, desk) ← turn "request" (desk.request order (sliceOf (moves.map (·.2))))
  let moves ← round (some ·.2) (each (moves.map (·.1)) (moves.map fun _ => request)) fun _ x m => swap <$> turn "join" (x.join m)
  let rec go (desk : Coordinator) (moves : List (Party × Vec U8)) : M World := do
    let ((replies, last), desk) ← turn "batch" (desk.batch (sliceOf (moves.map (·.2))))
    let moves ← round (some ·.2) (each (moves.map (·.1)) replies.val) fun j x m => do
      watch x last m
      swap <$> if last then do turn "verdict" (x.verdict (← seed flip _ "noise" j number) m) else turn "step" (x.step m)
    unless last do return ← go desk moves
    let (shown, desk) ← turn "committed" (desk.committed (sliceOf (moves.map (·.2))))
    let jobs := (each (moves.map (·.1)) (moves.map fun _ => shown)).filter fun x => w.named = 0 || w.named.testBit x.1
    let taken ← round (fun _ => none) jobs fun j x m => do return (j, (← turn "take" (x.take m)).2)
    return { w with parties := taken.foldl (fun l x => l.set x.1 x.2) (moves.map (·.1)), desk, batches := number }
  go desk moves
partial def sign (w : World) (g : key.Group) (S : U32) (ctx message : Slice U8) : M (ByteArray × World) := do
  let ids := (List.range 32).filter S.val.testBit
  -- With late approval, ahead counts the rounds before the Step that waits.
  let phase (ahead : Option Nat) := if ahead.isSome then 1 else 2
  let rec go (w : World) (ahead : Option Nat) (next : Turn) : M (ByteArray × World) := do
    let ask (list : Bool) (entries : Vec (Vec U8)) : M (ByteArray × World) := do
      if ahead == some 0 then begin 2
      let ahead := ahead.filter (· ≠ 0)
      let jobs := (ids.zip entries.val).filterMap fun (j, m) => w.parties[j]?.map (j, ·, m)
      let moves ← round (some ·.2.1) jobs fun j x m => do
        let approval ← Approval.new g S ctx message
        let some word := approval | throw "no approval"
        if list && ahead.isSome then return (j, ← turn "announce" (x.announce word m))
        let (a, y) ← x.sign (approval.filter fun _ => list) m
        match a, (← y.waiting).val.getLast?, list with
        | .Err .Order, some newest, false => return (j, ← turn "sign" ((← turn "approve" (y.approve word newest.list)).2.sign none m))
        | _, _, _ => return (j, ← passed "sign" a, y)
      let (next, desk) ← turn "round" (w.desk.round (sliceOf (moves.map (·.2.1))))
      go { w with desk, parties := moves.foldl (fun l x => l.set x.1 x.2.2) w.parties } (ahead.map (· - 1)) next
    match next with
    | .List x => ask true x
    | .Step x => ask false x
    | .Signed σ => return (ofVec σ, w)
    | .Empty =>
      let w ← fill w
      begin (if ahead.isSome then 1 else 2)
      let (next, desk) ← turn "resume" w.desk.resume
      go { w with desk } ahead next
  let ahead := if g.profile.late then some (match g.profile.form with | .Three => 2 | .Two => 1) else none
  begin (phase ahead)
  let (next, desk) ← turn "begin" (w.desk.begin S ctx message)
  go { w with desk } ahead next

def whole (form : String) (t n f : Nat) (long short : String) : M Unit := do
  let options := short.splitOn "-"
  let (named, pulled) := (options.contains "named", options.findSome? (·.toNat?))
  let (guarded, ran) := (named || options.contains "all", options.contains "run")
  let title := s!"{form} {t} of {n}" ++ (if named then " named" else if guarded then " all" else "") ++ pulled.elim "" (s!" levers {·}")
  let p ← given "row" (← called (Profile.impl.row (if form = "Three" then .Three else .Two) (usize t) (usize n) (usize f)))
  let p ← called (p.with_late_approval (options.contains "late"))
  let p ← called (sealed.Profile.with_guards p (if named then .Signers 0#u32 else if guarded then .All else .None))
  let p ← called (levers.Profile.with_levers p (byte (pulled.getD 0).toUInt8))
  let flip := (← get).flip
  let secret ← doing ((List.range n).mapM (seed flip 64#usize "kem" · 0))
  let kems := sliceOf (← doing (secret.mapM (seed_engine.setup.kem_key ·)))
  let holders ← given "holders" (← called (seed_engine.setup.holders kems))
  let terms : keys.Terms := ⟨p.n, p.f, holders, if long = "aes" then .Aes else .Keccak, p.slots⟩
  let on ← called (families.covering p)
  let all ← if guarded then setUp terms secret kems else if ran then setUpOn terms on secret kems else do
    -- The dealt keys stand in for those of a run, as in the tests of the crate.
    let dealt ← given "set-up" (← doing do seed_engine.keys.deal terms (.repeat _ (byte 5)) (← seed flip _ "set-up" 0 0))
    begin 0
    doing (dealt.val.mapM fun k => do
      passed "stored keys" (← keys.Keys.decode (← keys.Keys.encode { k with origin := .Run, salt := .repeat _ (byte 0) }).val.deref))
  doing (all.forM (seeded p))
  let (shares, all) ← generate p all kems
  let terms := (← given "keys" all.head?).terms
  let g := (← given "share" shares.head?).group
  if pulled.isNone && !ran then expect s!"{title} kid" (ofArray g.kid)
  -- Fixed signers among nine are every second holder.
  let moves ← called p.fixed
  let S ← if moves then pure 341#u32 else called (p.arc 1#usize p.t)
  let pace : coordinator.Schedule := ⟨3#usize, 3#usize, 9#usize, 9#usize⟩
  let (parties, desk) ← if moves then do
      let (parties, names) ← moveTo (← given "covering" on) (← given "family" (← called (families.for_signers p S))) shares all
      pure (parties, ← doing do passed "for signers" (← Coordinator.for_signers g terms pace names))
    else doing do
      let parties ← (shares.zip all).mapM fun (s, k) => do
        let x ← passed "new" (← Party.new s k)
        if named then x.admit (sliceOf [S]) else pure x
      pure (parties, ← passed "new" (← if named then Coordinator.for_named g terms pace S else Coordinator.new g terms pace))
  let (_, desk) ← turn "reschedule" (desk.reschedule { pace with least := 1#usize })
  let size := if ran then 4 else if pulled.isSome then 3 else 5
  let mut w : World := ⟨parties, desk, 0, size, if named || moves then S.val else 0, options.contains "short"⟩
  let (ctx, message) := (slice "context".toUTF8, slice "message".toUTF8)
  for i in if ran then [1] else [0, 1] do
    -- With lever (I) the second list sends the index first.
    if p.levers.val.testBit 4 then
      w := { w with desk := (← turn "index first" (coordinator.levers.Coordinator.index_first w.desk (i == 1))).2 }
    let (σ, w') ← sign w g (← if named || moves then pure S else called (p.arc (usize i) p.t)) ctx message
    w := w'
    unless ← called (mldsa.verify.verify .MlDsa65 g.pk.deref ctx message (slice σ)) do throw "the verifier refuses"
    expect (s!"{title} signature" ++ if ran then "" else s!" {i}") (← digest σ 32)
  expect s!"{title} transcript" (← squeezed (← get).hash 32)

def main : List String → IO UInt32
  | file :: form :: t :: n :: f :: long :: short :: flip => play (do
      let start : Meter := { hash := ← call mldsa.keccak.Xof.shake256, flip := " ".intercalate flip }
      (whole form t.toNat! n.toNat! f.toNat! long short).run' start) [file]
  | _ => pure 2
