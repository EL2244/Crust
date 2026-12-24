import Gyre.Party.Many.Statement.Codec
import Gyre.Records.Statement.Meanings
import Gyre.Party.Bridge.Statement.Translator
/-! # The translator: the adversary on bytes as an adversary of the party with typed inputs

The translator runs the adversary on bytes. It answers a query of the oracle on bytes from the typed oracle when the bytes are
a typed input, and from a private table otherwise. It keeps the public part of each member: the phase, the batch, the view, the
lock and the last two statements. Each message to a member becomes one or more moves of `Gyre.Records.Typed`, and the reply is
written back as bytes. What the code computes from public data alone, the translator computes itself.

It runs the adversary once, rewinds nothing, and programs only the cells of disclosed seeds. `decode` picks the one typed input behind
public bytes, and `within` is the polynomial through `f + 1` public points. Costs that no claim counts: a cell of the private table is
drawn whole (`2 ^ 25` values for four labels), `disclosed` scans a list at each call, and `skeleton` runs the public program again at
each frame. The number of a member in a record is turned into a party by the record's keys. The fields `twin`, `signed` and `kept` serve the proof and steer no reply. -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical Finset
open Gyre.Engine (Setup Party Rows Ext Event Plan)
open Gyre.Keyed (Key Digest Long)
open Gyre.Party.Bridge (Seed32 bitsOf bytesOf keyOf digestOf digestBytes Pub Stage overlay Committee.sig signedHeader parcelAt parcelOf interp soft
  echoKind showKind proofsOf)
open Gyre.Records (Proofs Sigs Public Tags)
open Gyre.Records.Typed (In Sent Head Parcel Use Hellos Sheet Record num)
abbrev TMove := Gyre.Records.Typed.Move
instance (p : Setup) (κ : Fixed) (K : ℕ) : Inhabited (primitives p κ K).kem.EK := ⟨([] : Bytes)⟩
instance (p : Setup) (κ : Fixed) (K : ℕ) : Inhabited (primitives p κ K).kem.CT := ⟨([] : Bytes)⟩
instance (p : Setup) (κ : Fixed) (K : ℕ) : Inhabited (primitives p κ K).sig.Sig := ⟨([] : Bytes)⟩

variable {p : Setup} (κ : Fixed) (K : ℕ)
abbrev Calls (p : Setup) (κ : Fixed) (K : ℕ) := In p (primitives p κ K) ⊕ TMove p (primitives p κ K)
abbrev Replies (p : Setup) (κ : Fixed) (K : ℕ) := Two (In.Out (p := p) (π := primitives p κ K)) (fun _ : TMove p (primitives p κ K) => Sent p (primitives p κ K))
/-- The public part of a member and the seed that the translator draws for it and shows at disclosure, with its number among the processes of the game below. -/
structure Shade (p : Setup) where
  (n : ℕ) (me : ℕ) (party : Party p) (slot : ℕ) (com next : Reshare.Committee p) (job : Job) (task : Task) (name : Bytes) (hello : Bytes) (seen : ℕ)
  (batch : Batch) (phase : Stage p) (approved : Option Bytes) (seed : Bytes) (stored : Option (Bytes × Rho × Vec 6 Fq × Bytes))
/-- The party with a number in the member's record. -/
def Shade.at (x : Shade p) (l : ℕ) : Option (Party p) := Records.Typed.member x.com l
/-- `disk` holds what is public of each share, and `opened` each disclosed seed with its keys and coins by number. -/
structure Desk (p : Setup) where
  (seeds : List (Party p × Bytes × Bytes)) (shades : List (Shade p)) (disk : List (Entry p Sharing)) (gone : List ℕ)
  (opened : List (Bytes × Bytes × ℕ × List Bytes × List Bytes)) (signed : List (Bytes × Bytes)) (twin : Bool) (kept : List (Bytes × Bytes))
/-- The desk as a state of the game, for its lookups. -/
def Desk.state (s : Desk p) : State p Unit Sharing := ⟨s.seeds.map fun x => (x.1, x.2.1), [], s.disk, s.gone, [], []⟩
/-- The translator also calls a private table on bytes. -/
abbrev Inner (p : Setup) (κ : Fixed) (K : ℕ) := Two (Replies p κ K) fun x : Label × Input => x.1.Out
abbrev Tr (p : Setup) (κ : Fixed) (K : ℕ) := StateT (Desk p) (Prog (Calls p κ K ⊕ Label × Input) (Inner p κ K))
def askT (x : In p (primitives p κ K)) : Tr p κ K x.Out := StateT.lift (call (R := Inner p κ K) (.inl (.inl x)))
def moveT (mv : TMove p (primitives p κ K)) : Tr p κ K (Sent p (primitives p κ K)) := StateT.lift (call (R := Inner p κ K) (.inl (.inr mv)))
def drawT {α : Type} [Fintype α] [Nonempty α] : Tr p κ K α := StateT.lift (sample (unif α))
variable (wide : Bool)
/-- A cell of the private table. As in the code's game, an input of `2 ^ 64` bytes or more has a fixed value. -/
def fresh (x : Label × Bytes) : Tr p κ K x.1.Out :=
  if h : x.2.length < 2 ^ 64 then StateT.lift (call (R := Inner p κ K) (.inr (x.1, ⟨x.2, h⟩))) else pure default
/-- A typed value inside the value on bytes, the rest from the private table. -/
def lift : (y : In p (primitives p κ K)) → (l : Label) → y.Out → l.Out → l.Out
  | .mask .., .keyMask, v, r | .mask .., .spareMask, v, r | .half .., .padHalf, v, r | .tagKey .., .tagKey, v, r
  | .tag .., .tag, v, r => fun i => if i.val < 32 then (bytesOf v).getD i.val 0 else r i
  | .kappa .., .keyName, v, _ | .hash _, .digest, v, _ | .hash _, .view, v, _ => fun i => (v i : Fin 256)
  | .stream .., .points, v, _ | .pad .., .pads, v, _ | .give .., .give, v, _ => v
  | .coin _, .challenge, v, r => fun k => if h : k.val < 16 then v ⟨k.val, h⟩ else r k
  | _, _, _, r => r
/-- The keys or coins of a disclosed seed. -/
def disclosed (s : Desk p) (l : Label) (b : Bytes) : Option Bytes :=
  (s.opened.findSome? fun y => if b.take (32 + 64 + 4) = y.1 ++ y.2.1 ++ word y.2.2.1 then
    let i := number (b.drop (32 + 64 + 4))
    if i = 0 then none else (if l = .dealtKey then y.2.2.2.1 else y.2.2.2.2)[i - 1]?
    else none).filter fun _ => (l = .dealtKey ∨ l = .spareCoins) ∧ b.length = 32 + 64 + 8
/-- The answer to a query on bytes. -/
def hashB (x : Label × Bytes) : Tr p κ K x.1.Out := do
  let r ← fresh κ K x
  match disclosed (← get) x.1 x.2 with
  | some k => pure (overlay x.1 k r)
  | none => match decode κ K wide x with
    | some y => (fun v => lift κ K y x.1 v r) <$> askT κ K y
    | none => pure r
def dig (k : ℕ) (b : Bytes) : Tr p κ K Bytes := (fun v => List.ofFn fun i => v i) <$> hashB κ K wide (.digest, byte k :: b)
def viewT (V : Bytes) (k : ℕ) (b : Bytes) : Tr p κ K Bytes := (fun v => List.ofFn fun i => v i) <$> hashB κ K wide (.view, V ++ byte k :: b)
/-- The digest of a text that an honest party signs in this move. Two texts with one digest in one move would get the same coins in the
code, so the translator marks them. -/
def noteSig (k : ℕ) (b : Bytes) : Tr p κ K Bytes := do
  let y ← dig κ K wide k b
  let t := byte k :: b
  modify fun s => if t.length < 2 ^ 64 then
    { s with signed := (t, y) :: s.signed, twin := s.twin || decide (∃ e ∈ s.signed, e.1 ≠ t ∧ e.2 = y) } else s
  pure y
/-- A digest that names a purpose, a record, a link key, a key or a sharing. Its text is kept across moves, and two texts with one digest are marked. -/
def noteKept (k : ℕ) (b : Bytes) : Tr p κ K Bytes := do
  let y ← dig κ K wide k b
  let t := byte k :: b
  modify fun s => if t.length < 2 ^ 64 then
    { s with kept := (t, y) :: s.kept, twin := s.twin || decide (∃ e ∈ s.kept, e.2 = y ∧ e.1 ≠ t) } else s
  pure y
def purposeT (c : Committee) : Tr p κ K Bytes :=
  noteKept κ K wide 1 (c.label ++ c.origin ++ c.parent ++ [byte c.f, byte c.T, byte c.keys.length] ++ c.keys.flatten)
def recordT (c : Committee) : Tr p κ K Bytes := do noteKept κ K wide 2 ((← purposeT κ K wide c) ++ c.all.flatMap c.linkKey)
def keyNameT (rho : Rho) (t : Vec 6 Fq) : Tr p κ K Bytes := dig κ K wide 4 (List.ofFn rho ++ pack (List.ofFn t))
def taskNameT (x : Task) : Tr p κ K Bytes := do
  let s ← x.sharing.elim (pure []) fun s => (s.name ++ ·) <$> keyNameT κ K wide s.rho s.t
  dig κ K wide 7 ([byte (match x.kind with | .keygen => 0 | .sign => 1 | .reshare => 2), byte x.attempts, byte x.atOnce, byte x.wide.toNat] ++
    (← recordT κ K wide x.who) ++ s ++ (← x.target.elim (pure []) (recordT κ K wide)))
/-- The record is valid, as the code checks it. -/
def validT (c : Committee) : Tr p κ K Prop := do
  let u ← purposeT κ K wide c
  let d ← c.all.mapM fun i => dig κ K wide 3 (u ++ c.linkKey i)
  pure (1 ≤ c.f ∧ 2 * c.f + 1 ≤ c.T ∧ c.T ≤ c.keys.length ∧ c.keys.length ≤ 128 ∧ c.links.length = c.keys.length ∧ c.keys.Nodup ∧
    (c.all.map c.linkKey).Nodup ∧ ∀ i ∈ c.all, (c.keys.getD (i - 1) []).length = 2592 ∧
      (c.links.getD (i - 1) []).length = kemBytes + sigBytes ∧ κ.validKey (c.linkKey i) ∧
      Committee.sig κ c i "gyre/link" (d.getD (c.all.idxOf i) []) ((c.links.getD (i - 1) []).drop kemBytes))
def sigBytes' (σ : Option (primitives p κ K).sig.Sig) : Bytes := (σ.map fun s => (show Bytes from s)).getD (zeros sigBytes)

/-! ## What the code checks on public data -/
def objectionsT (c : Committee) (within : List ℕ) (b : Bytes) (i : ℕ) : Tr p κ K (Option (List (ℕ × ℕ))) := do
  let l := (List.range ((b.length - i) / (2 + sigBytes))).map fun k => cut b (i + k * (2 + sigBytes)) (2 + sigBytes)
  let pair (r : Bytes) : ℕ × ℕ := ((r.getD 0 0).val, (r.getD 1 0).val)
  let d ← l.mapM fun r => dig κ K wide 11 (c.linkKey (pair r).1 ++ c.keys.getD ((pair r).2 - 1) [])
  pure (if i ≤ b.length ∧ (b.length - i) % (2 + sigBytes) = 0 ∧ (l.map fun r => 256 * (pair r).1 + (pair r).2).Pairwise (· < ·) ∧
      ∀ k < l.length, let r := l.getD k []; (pair r).1 ≠ (pair r).2 ∧ (pair r).1 ∈ within ∧ (pair r).2 ∈ within ∧
        Committee.sig κ c (pair r).1 "gyre/objection" (d.getD k []) (r.drop 2)
    then some (l.map pair) else none)
/-- The batch that a first message names, as the code reads it, for a task with the given name. -/
def batchT (x : Task) (name b : Bytes) : Tr p κ K (Option Batch) := do
  let some listed := parties b 0 x.who.all | pure none
  let m := listed.length; let size := helloHead + sigBytes; let stop := 1 + m * (1 + size)
  let hello (k : ℕ) := cut b (1 + m + k * size) size
  let some objs ← objectionsT κ K wide x.who listed b stop | pure none
  let d ← (List.range m).mapM fun k => dig κ K wide 12 (name ++ byte (listed.getD k 0) :: (hello k).take helloHead)
  if x.who.T ≤ m ∧ m ≤ x.who.T + x.who.f ∧ ∀ k < m, κ.validKey (cut (hello k) 64 kemBytes) ∧
      Committee.sig κ x.who (listed.getD k 0) "gyre/hello" (d.getD k []) ((hello k).drop helloHead) then
    let sid ← dig κ K wide 13 (name ++ b.take (1 + m) ++ heads b (1 + m) m helloHead size ++ heads b stop objs.length 2 (2 + sigBytes))
    pure (some ⟨sid, listed, (List.range m).map fun k => cut (hello k) 64 kemBytes, objs, x.who.f, x.rows m + 16⟩)
  else pure none
/-- The header parses, and the parcel has its form and the digest that the header names. -/
def fitsT (B : Batch) (i l : ℕ) (header parcel : Bytes) : Tr p κ K Prop := do
  let d ← dig κ K wide 16 parcel
  pure (header.length = B.headerLen ∧ (unpack header (64 * B.listed.length) (16 * (B.f + 1))).isSome ∧
    parcel.length = B.parcelLen i l ∧ d = cut header (64 * B.listed.idxOf l) 64 ∧ (l ∉ B.seeded i → (unpack parcel parcelHead B.len).isSome))
variable (x : Shade p)
/-- The dealers and the request of a test whose lengths, digests and signatures hold, as the code checks them. -/
def wellFormedT (header b : Bytes) : Tr p κ K (Option (List ℕ × Request)) := do
  let B := x.batch
  let some D := parties b 0 B.listed | pure none
  let some req := request b (parcelAt B x.me D D.length) D B.f | pure none
  let ok ← (List.range D.length).mapM fun k => do
    let i := D.getD k 0; let h := (signedHeader B D b k).take B.headerLen
    let f ← if i = x.me then pure (h = header) else fitsT κ K wide B i x.me h (parcelOf B x.me D b k)
    let d ← dig κ K wide 14 (B.sid ++ byte i :: h)
    pure (f ∧ Committee.sig κ x.task.who i "gyre/header" d ((signedHeader B D b k).drop B.headerLen))
  pure (if x.task.who.T ≤ D.length ∧ x.me ∈ D ∧ (x.task.kind = .sign → x.task.fit ((B.len - 16) * (D.length - B.f)) ≠ 0) ∧
    ∀ k < D.length, ok.getD k False then some (D, req) else none)

/-! ## Between bytes and typed values -/
def parcelBytes (w : Parcel (primitives p κ K)) : Bytes := (show Bytes from w.ct) ++ bytesOf w.c ++ digestBytes w.kappa ++ pack w.item
def headOf (B : Batch) (h : Bytes) : Head p :=
  ⟨(List.range B.listed.length).map fun k => digestOf (cut h (64 * k) 64),
    fun k => let v := (unpack h (64 * B.listed.length) (16 * (B.f + 1))).getD []; fun e => v.getD (16 * k.val + e.val) 0⟩
def parcelIn (B : Batch) (i me : ℕ) (b : Bytes) : Parcel (primitives p κ K) :=
  ⟨b.take kemBytes, keyOf (cut b kemBytes 32), digestOf (cut b sealBytes 64),
    if me ∈ B.seeded i then [] else (unpack b parcelHead B.len).getD []⟩
def hellosOf (c : Reshare.Committee p) (B : Batch) (b : Bytes) : Hellos p (primitives p κ K) := fun l =>
  let m := B.listed.length; let k := B.listed.idxOf (num c l); let hello := cut b (1 + m + k * (helloHead + sigBytes)) helloHead
  if num c l ∈ B.listed then some (digestOf (hello.take 64), (show (primitives p κ K).kem.EK from cut hello 64 kemBytes)) else none
def typedJob (x : Task) : Records.Typed.Job := match x.kind, x.sharing with
  | .sign, some s => .sign (digestOf s.name) (x.atOnce - 1) x.attempts
  | .reshare, some s => .reshare (digestOf s.name) (byte x.attempts, byte x.atOnce) | _, _ => .keygen (byte x.attempts, byte x.atOnce)
def sheet (c : Committee) : Sheet (primitives p κ K) := ⟨c.label, digestOf c.origin, digestOf c.parent, c.f, c.T, c.keys, c.all.map c.linkKey⟩
/-- The signatures on the link keys of a record, by party. -/
def linkSigs (com : Reshare.Committee p) (c : Committee) : Sigs p (primitives p κ K) := fun j =>
  some (show (primitives p κ K).sig.Sig from (c.links.getD (num com j - 1) []).drop kemBytes)
def sharingKey (x : Task) : Rho × Vec 6 Fq := (x.sharing.map fun s => (s.rho, s.t)).getD (0, 0)

variable (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
/-- Where the member stands in its program, on public data alone. -/
def skeleton (x : Shade p) (r : Pub p) : Plan Fq × Bool := if r.halted then (.stop, false) else
  let a : Reshare.Name p := .born x.com 0 (fun _ => none) [] (sharingKey x.task).1 (sharingKey x.task).2
  (Reshare.program x.task.suite H E ((x.batch.len - 16) * (r.D.length - x.batch.f)) (0 : Vec 5 Fq) 0 (match typedJob x.task with
    | .keygen _ => .keygen x.com | .sign _ w B => .sign a w B | .reshare .. => .reshare a x.next)).run r.events
def statusT (n : ℕ) : Tr p κ K (Sent p (primitives p κ K)) := moveT κ K (.status n)
def setShade (x : Shade p) : Tr p κ K Unit := modify fun s => { s with shades := s.shades.set x.n x }
/-- Tags for each other dealer, in order. A dealer whose key failed gets a tag under the zero key, as in the code. -/
def tagsT (x : Shade p) (r : Pub p) (y : Bytes) (τ : Tags p) : Tr p κ K Bytes :=
  (fun l => l.flatten) <$> (r.D.filter (· ≠ x.me)).mapM fun l => match (x.at l).bind τ with
    | some k => pure (bytesOf k)
    | none => do
      let tk ← hashB κ K wide (.tagKey, zeros 32 ++ x.batch.sid ++ word l ++ word x.me)
      (fun v => (List.ofFn fun i => v i).take 32) <$> hashB κ K wide (.tag, (List.ofFn fun i => tk i).take 32 ++ x.batch.sid ++ word x.me ++ word l ++ y)
def statementText (x : Shade p) (r : Pub p) (kind : ℕ) (body : Bytes) : Bytes :=
  byte kind :: x.batch.sid ++ (if kind = 7 then zeros 64 else r.view) ++ body
def statementT (x : Shade p) (r : Pub p) (kind : ℕ) (body : Bytes) : Tr p κ K Bytes := dig κ K wide 17 (statementText x r kind body)
/-- The view and events that the typed process shows. -/
def refresh (x : Shade p) (r : Pub p) : Tr p κ K (Pub p × Bool) := do
  let o ← statusT κ K x.n
  pure (match o.seen with
    | some (rest, V) => ({ r with events := rest, view := digestBytes V, halted := o.halted }, o.halted)
    | none => ({ r with halted := o.halted }, o.halted))
/-- The groups of the requested blocks, in the form of the typed move. -/
def groupsOf (x : Shade p) (req : Request) : ℕ → Option (Finset (Party p)) := fun k =>
  if k + 1 ∈ req.blocks then some (Records.Typed.setOf x.com (req.group x.batch.f (k + 1))) else none
/-- Enters nodes of the program until one needs a message, and replies as the code does. It runs on fuel, 64 at each call, spends one unit for each challenge,
and replies with a complaint when none is left. Programs of the code's tasks take at most 60 challenges in a row. -/
def enterT (x : Shade p) (last : Bool) (req : Request) : ℕ → Pub p → Tr p κ K Bytes
  | 0, _ => pure [3]
  | fuel + 1, r0 => do
    let (r, halted) ← refresh κ K x r0
    let (c, locked) := skeleton H E x r
    let r := { r with locked }
    let done (out : Bytes) (r : Pub p) : Tr p κ K Bytes := do setShade κ K { x with phase := .running r }; pure out
    if halted then return ← done [if locked then 7 else 3] r
    match c with
    | .coin _ => do let _ ← moveT κ K (.coin x.n); enterT x last req fuel r
    | .sum v _ => if ¬ last then done [2] r else do
      let o ← moveT κ K (.parts x.n (groupsOf x req))
      let n := v.length; let m := r.D.length
      let part := req.blocks.flatMap fun b => if x.me ∈ req.group x.batch.f b then (o.values.take (b * n / m)).drop ((b - 1) * n / m) else []
      done (2 :: pack part) r
    | .echo _ => do
      let o ← moveT κ K (.vouch x.n)
      let y ← statementT κ K wide x r (echoKind r) (zeros 64)
      let t ← tagsT κ K wide x r y o.tags
      done (4 :: t) { r with stated := some y, earlier := r.stated, text := statementText x r (echoKind r) (zeros 64), earlierText := r.text }
    | .show v note _ => do
      let r := { r with shown := if ¬ r.locked then 0 else if note = [] then r.shown + 1 else 1 }
      let o ← moveT κ K (.release x.n)
      let body ← dig κ K wide 19 (pack o.values)
      let y ← statementT κ K wide x r (showKind r) body
      let t ← tagsT κ K wide x r y o.tags
      done (5 :: pack o.values ++ t) { r with
        stated := some y, earlier := r.stated, own := o.values, text := statementText x r (showKind r) body, earlierText := r.text }
    | .tell _ _ => do
      let o ← moveT κ K (.release x.n)
      let V := r.view
      let (r, _) ← refresh κ K x r
      if x.task.kind ≠ .reshare then done (10 :: pack o.values) r else do
        let digests := (o.digests.map digestBytes).flatten
        let _ ← noteSig κ K wide 22 (x.name ++ x.batch.sid ++ V ++ digests)
        done (8 :: digests ++ sigBytes' κ K (o.sigs x.party) ++
          (Records.Typed.everyone x.next).flatMap fun j => (o.parcels j).elim [] (giftBytes κ K)) { r with view := V }
    | .ask _ => done [7] r
    | .store rho t _ => do
      let name ← noteKept κ K wide 5 (x.batch.sid ++ r.view ++ (← noteKept κ K wide 4 (List.ofFn rho ++ pack (List.ofFn t))))
      if ¬ Ends rho then done [7] r else do
        let d ← noteSig κ K wide 6 (x.name ++ (PK.of (rho, E rho) t).encode ++ name)
        let o ← moveT κ K (.certify x.party (digestOf d))
        setShade κ K { x with phase := .running r, stored := some (name, rho, t, 7 :: sigBytes' κ K (o.sigs x.party)) }
        pure [7]
    | _ => done [if locked then 7 else 3] r

/-! ## Messages to a member -/
/-- The proofs of a list, in the form of the typed moves. -/
def proofsIn (c : Reshare.Committee p) (l : List (ℕ × Bytes)) : Proofs p (primitives p κ K) := fun i => (l.find? (·.1 = num c i)).map fun a =>
  if a.2.length = 32 then .inl (keyOf a.2) else .inr (show (primitives p κ K).sig.Sig from a.2)
/-- The polynomial of degree at most `f` through place `c` of the vectors at the points. -/
def within (f : ℕ) (pts : List ℕ) (vals : List (List Fq)) (c : ℕ) : Engine.Poly p :=
  epsilon fun q => (∀ e, f < e.val → q e = 0) ∧ ∀ k < pts.length, ∑ e, q e * (pts.getD k 0 : Fq) ^ e.val = (vals.getD k []).getD c 0
/-- Each valid objection against the member gets a fresh encapsulation of the same key. -/
def answerT (x : Shade p) (b : Bytes) : Tr p κ K (Except Abort Bytes) := do
  let c := x.task.who
  let some l ← objectionsT κ K wide c x.batch.listed b 0 | pure (throw .malformed)
  let out ← (l.filter (·.2 = x.me)).mapM fun a => do
    let k := l.idxOf a
    match x.at a.1 with
    | some by' => do
      let o ← moveT κ K (.answer x.n by' (show (primitives p κ K).sig.Sig from (cut b (k * (2 + sigBytes)) (2 + sigBytes)).drop 2))
      pure ((o.ct.map fun ct => (show Bytes from ct)).getD [] ++ (o.keys.head?.map bytesOf).getD [])
    | none => pure []
  pure (pure (12 :: out.flatten))
def runT (x : Shade p) (last : Bool) (r : Pub p) (kind : ℕ) (b : Bytes) : Tr p κ K (Except Abort Bytes) := do
  let (c, _) := skeleton H E x r
  let asked (i : ℕ) : Option Request := request b i r.D x.batch.f
  let go (r : Pub p) (req : Request) : Tr p κ K (Except Abort Bytes) := pure <$> enterT κ K wide H E Ends x last req 64 r
  let events := r.events.length
  let moved : Tr p κ K Bool := do let (r', _) ← refresh κ K x r; pure (events < r'.events.length)
  match kind, r.locked, c with
  | 11, false, _ => answerT κ K wide x b
  | 12, false, c => do
    let some l := parties b 0 x.batch.listed | pure (throw .malformed)
    match c with
    | .sum v _ => match asked (1 + l.length * (1 + sealBytes)) with
      | some req => if ¬ last then pure (pure [2]) else do
        let o ← moveT κ K (.parts x.n (groupsOf x req))
        pure (pure (2 :: pack ((req.blocks.flatMap fun k => if x.me ∈ req.group x.batch.f k then
          (o.values.take (k * v.length / r.D.length)).drop ((k - 1) * v.length / r.D.length) else []))))
      | none => pure (throw .malformed)
    | .echo _ => do
      let o ← moveT κ K (.vouch x.n)
      let y ← statementT κ K wide x r 1 (zeros 64)
      let t ← tagsT κ K wide x r y o.tags
      setShade κ K { x with phase := .running { r with
        stated := some y, earlier := r.stated, text := statementText x r 1 (zeros 64), earlierText := r.text } }
      pure (pure (4 :: t))
    | .show .. => pure (throw .outOfTurn)
    | _ => pure (pure [3])
  | 3, false, .sum v _ => match unpack b 0 v.length, asked (packedLen v.length) with
    | some o, some req => do let _ ← moveT κ K (.sums x.n o); go r req
    | _, _ => pure (throw .malformed)
  | 4, false, .sum v _ => match asked 0 with
    | some req => if ¬ last then pure (pure [2]) else do
      let o ← moveT κ K (.parts x.n (groupsOf x req))
      pure (pure (2 :: pack ((req.blocks.flatMap fun k => if x.me ∈ req.group x.batch.f k then
        (o.values.take (k * v.length / r.D.length)).drop ((k - 1) * v.length / r.D.length) else []))))
    | none => pure (throw .malformed)
  | 5, _, .echo _ => match proofsOf r.D b 0 with
    | some l => do let _ ← moveT κ K (.pass x.n (proofsIn κ K x.com l)); if ← moved then go r ⟨[], []⟩ else pure soft
    | none => pure soft
  | 6, _, .show v _ _ => do
    let f := x.batch.f; let n := v.length
    let some base := parties b 0 r.D | pure soft
    if base.length ≠ f ∨ x.me ∈ base then return soft
    let some l := proofsOf r.D b (1 + f + f * packedLen n) | pure soft
    let some u := (List.range f).mapM fun k => unpack b (1 + f + k * packedLen n) n | pure soft
    let P := (List.range n).map fun c => x.com.cut (within (p := p) f (base ++ [x.me]) (u ++ [r.own]) c)
    let _ ← moveT κ K (.take x.n P (proofsIn κ K x.com l))
    if ← moved then go r ⟨[], []⟩ else pure soft
  | 7, true, .ask _ => do
    if x.approved ≠ some (← dig κ K wide 20 b) then return soft
    let _ ← moveT κ K (.message x.n b none)
    pure <$> enterT κ K wide H E Ends { x with approved := none } last ⟨[], []⟩ 64 r
  | 10, true, .ask _ => do
    let some s := x.task.sharing | pure soft
    let some l := parties b 0 x.task.who.all | pure soft
    let stop := 1 + l.length * (1 + sigBytes)
    if ¬ (l.length = x.task.who.T ∧ stop < b.length ∧ Member.IsRequest (b.drop stop)) then return soft
    let σ : Sigs p (primitives p κ K) := fun i => if num x.com i ∈ l then some (show (primitives p κ K).sig.Sig from cut b (1 + l.length + l.idxOf (num x.com i) * sigBytes) sigBytes) else none
    let _ ← moveT κ K (.message x.n (b.drop stop) (some σ))
    if ← moved then go r ⟨[], []⟩ else pure soft
  | 8, false, _ => do
    let o ← moveT κ K (.vote x.n)
    let y ← statementT κ K wide x r 7 (zeros 64)
    let t ← tagsT κ K wide x r y o.tags
    setShade κ K { x with phase := .running { r with
      vote := .cast, halted := true, stated := some y, earlier := r.stated, text := statementText x r 7 (zeros 64), earlierText := r.text } }
    pure (pure (4 :: t))
  | _, _, _ => pure (throw .outOfTurn)

/-- After a test: objections, or the start of the program. -/
def afterTest (x : Shade p) (last : Bool) (test : Bytes) (D : List ℕ) (req : Request) (o : Sent p (primitives p κ K)) : Tr p κ K (Except Abort Bytes) := do
  let late := D.filter fun i => ((x.at i).bind o.sigs).isSome
  if late ≠ [] then do
    setShade κ K { x with phase := .objected late test }
    let c := x.task.who
    let _ ← late.mapM fun i => noteSig κ K wide 11 (c.linkKey x.me ++ c.keys.getD (i - 1) [])
    pure (pure (11 :: late.flatMap fun i => byte x.me :: byte i :: sigBytes' κ K ((x.at i).bind o.sigs)))
  else pure <$> enterT κ K wide H E Ends x last req 64 ⟨D, [], false, 0, .none, [], [], none, none, [], [], [], false⟩
/-- The typed form of a test message. -/
def testOf (x : Shade p) (D : List ℕ) (b : Bytes) : Finset (Party p) × (Party p → Option (Head p)) × (Party p → Option (Parcel (primitives p κ K))) ×
    Sigs p (primitives p κ K) :=
  let B := x.batch; let num := num x.com; let k (i : Party p) := D.idxOf (num i)
  (Records.Typed.setOf x.com D, fun i => if num i ∈ D then some (headOf B ((signedHeader B D b (k i)).take B.headerLen)) else none,
    fun i => if num i ∈ D ∧ num i ≠ x.me then some (parcelIn κ K B (num i) x.me (parcelOf B x.me D b (k i))) else none,
    fun i => if num i ∈ D then some (show (primitives p κ K).sig.Sig from (signedHeader B D b (k i)).drop B.headerLen) else none)
/-- One message, by its first byte and its body. -/
def handleT (x : Shade p) (last : Bool) (kind : ℕ) (b : Bytes) : Tr p κ K (Except Abort Bytes) := do
  let num := num x.com
  match kind, x.phase with
  | 1, .hello => do
    let some B ← batchT κ K wide x.task x.name b | pure (throw .malformed)
    if x.me ∉ B.listed ∨ cut b (1 + B.listed.length + B.listed.idxOf x.me * (helloHead + sigBytes)) helloHead ≠ x.hello.take helloHead then
      return throw .malformed
    let m := B.listed.length; let size := helloHead + sigBytes
    let hs : Sigs p (primitives p κ K) := fun l => if num l ∈ B.listed then
      some (show (primitives p κ K).sig.Sig from (cut b (1 + m + B.listed.idxOf (num l) * size) size).drop helloHead) else none
    let os : Party p → Sigs p (primitives p κ K) := fun l i => let k := B.objections.idxOf (num l, num i)
      if (num l, num i) ∈ B.objections then some (show (primitives p κ K).sig.Sig from (cut b (1 + m * (1 + size) + k * (2 + sigBytes)) (2 + sigBytes)).drop 2) else none
    let o ← moveT κ K (.deal x.n (hellosOf κ K x.com B b) hs os)
    let some (h, w) := o.head | pure (throw .malformed)
    let σ ← drawT κ K (α := Seed32)
    setShade κ K { x with batch := B, phase := .dealt (h.lines x.com), seed := List.ofFn σ }
    let _ ← noteSig κ K wide 14 (B.sid ++ byte x.me :: h.lines x.com)
    let sg := sigBytes' κ K (o.sigs x.party)
    pure (pure (1 :: h.lines x.com ++ sg ++ (B.listed.flatMap fun l => (((x.at l).bind w).map (parcelBytes κ K)).getD [])))
  | 2, .dealt header => do
    let some (D, req) ← wellFormedT κ K wide x header b | pure (throw .malformed)
    let (D', h, w, s) := testOf κ K x D b
    let o ← moveT κ K (.test x.n D' h w s fun _ => none)
    afterTest κ K wide H E Ends x last b D req o
  | 11, .objected .. => answerT κ K wide x b
  | 12, .objected missing test => do
    let some l := parties b 0 x.batch.listed | pure (throw .malformed)
    let some D := parties test 0 x.batch.listed | pure (throw .malformed)
    let some req := request b (1 + l.length * (1 + sealBytes)) D x.batch.f | pure (throw .malformed)
    if l ≠ missing then return throw .malformed
    let (D', h, w, s) := testOf κ K x D test
    let a : Party p → Option ((primitives p κ K).kem.CT × Key) := fun i => if num i ∈ l then
      let sl := cut b (1 + l.length + l.idxOf (num i) * sealBytes) sealBytes; some (sl.take kemBytes, keyOf (cut sl kemBytes 32)) else none
    let o ← moveT κ K (.test x.n D' h w s a)
    afterTest κ K wide H E Ends x last test D req o
  | _, .running r => match r.vote with
    | .none => runT κ K wide H E Ends x last r kind b
    | .cast => if kind ≠ 9 then pure (throw .outOfTurn) else match proofsOf r.D b 0 with
      | some l => do
        let o ← moveT κ K (.disclose x.n (proofsIn κ K x.com l))
        if o.keys = [] then return soft
        let part (i : ℕ) := (Records.Typed.everyone x.com).map fun j => bytesOf (o.keys.getD (i + j.val) 0)
        modify fun s => { s with opened := (x.seed, x.batch.sid, x.me, part 0, part p.N) :: s.opened }
        setShade κ K { x with phase := .running { r with vote := .disclosed } }
        pure (pure (6 :: x.seed))
      | none => pure soft
    | .disclosed => pure (throw .outOfTurn)
  | _, _ => pure (throw .outOfTurn)
/-- A signature on one of the last two statements that the member has tagged. -/
def attestT (x : Shade p) (b : Bytes) : Tr p κ K (Except Abort Bytes) := do
  if b.length ≠ 65 ∨ b.head? ≠ some 13 then return throw .malformed
  let .running r := x.phase | pure (throw .outOfTurn)
  if r.stated ≠ some b.tail ∧ r.earlier ≠ some b.tail then return throw .outOfTurn
  let _ ← noteSig κ K wide 17 (if r.stated = some b.tail then r.text else r.earlierText)
  let o ← moveT κ K (.attest x.n (digestOf b.tail))
  pure (pure (14 :: sigBytes' κ K (o.sigs x.party)))
/-- The frames of a delivery, as the code reads them. -/
def framesT : ℕ → ℕ → Except Abort Bytes → Bytes → Tr p κ K (Except Abort Bytes)
  | fuel + 1, n, last, b@(_ :: _) => do
    let some x := (← get).shades[n]? | pure last
    let num := number (b.take 4); let len := number (cut b 4 4); let m := cut b 8 len
    if b.length < 9 ∨ len = 0 ∨ b.length < 8 + len then return throw .malformed
    if num = 2 ^ 32 - 1 then return ← attestT κ K wide x m
    if x.seen < num ∨ num = 2 ^ 32 - 2 then return throw .malformed
    if num < x.seen then return ← framesT fuel n last (b.drop (8 + len))
    match ← handleT κ K wide H E Ends x (b.length = 8 + len) (m.headD 0).val m.tail with
    | .ok reply => do
      modify fun s => { s with shades := s.shades.modify n fun y => { y with seen := y.seen + 1 } }
      framesT fuel n (pure reply) (b.drop (8 + len))
    | .error e => pure (throw e)
  | _, _, last, _ => pure last
def deliverT (n : ℕ) (b : Bytes) : Tr p κ K (Except Abort Bytes) := do
  let some x₀ := (← get).shades[n]? | pure (throw .outOfTurn)
  let y ← (match ← framesT κ K wide H E Ends b.length n (if b = [] then pure (9 :: word x₀.seen) else throw .outOfTurn) b with
    | .error .tooFew | .error .notApproved => (fun s => pure (13 :: word ((s.shades[n]?.map (·.seen)).getD 0))) <$> get
    | y => pure y : Tr p κ K _)
  let s ← get
  let some x := s.shades[n]? | pure y
  setShade κ K { x with stored := none, job := x₀.job }
  match x.stored with
  | some (name, rho, t, cert) => do
      let keep := (s.state.held x.slot).isNone ∧ ¬ s.state.had id x.party name
      modify fun s => { s with
        disk := s.disk ++ [⟨x.party, x.slot, ⟨rho, t, name⟩, x.task.who, [], True⟩]
        gone := if keep then s.gone else s.disk.length :: s.gone }
      pure (if keep then pure cert else y)
  | none => pure y

/-! ## The moves of the game on bytes -/
/-- The task is valid, as the code checks it. -/
def taskT (x : Task) : Tr p κ K Prop := do
  let ok ← validT κ K wide x.who
  let next ← x.target.elim (pure True) fun c => do pure ((← validT κ K wide c) ∧ c.parent = (← recordT κ K wide x.who))
  pure (ok ∧ next ∧ (x.sharing.isSome ↔ x.kind ≠ .keygen) ∧ (∀ c ∈ x.target, ∀ s ∈ x.sharing, c.origin = s.name) ∧
    (x.kind = .keygen → x.who.origin = zeros 64 ∧ x.who.parent = zeros 64) ∧
    (x.kind = .sign → 1 ≤ x.attempts ∧ x.attempts ≤ 64 ∧ 1 ≤ x.atOnce ∧ x.atOnce ≤ 8))
/-- The gifts of a message to newcomer number `j`, by giver. -/
def giftsIn (com : Reshare.Committee p) (n : ℕ) (givers : List ℕ) (b : Bytes) : Records.Typed.Gifts p (primitives p κ K) := fun i =>
  let k := 129 + givers.length + givers.idxOf (num com i) * (64 * n + sigBytes + kemBytes + packedLen 1280)
  let parcel := cut b (k + 64 * n + sigBytes) (kemBytes + packedLen 1280)
  if num com i ∈ givers then (unpack parcel kemBytes 1280).map fun v => ((List.range n).map fun l => digestOf (cut b (k + 64 * l) 64),
    (show (primitives p κ K).sig.Sig from cut b (k + 64 * n) sigBytes), (show (primitives p κ K).kem.CT from parcel.take kemBytes), (v.getD · 0)) else none
/-- The answer to a move of the adversary on bytes. -/
def answerB (pub : Public p.N (primitives p κ K)) (x : Move p) : Tr p κ K x.Reply :=
  let com (c : Committee) : Reshare.Committee p := ((sheet κ K c).seated pub).com
  let no : Tr p κ K (Except Abort Bytes) := pure (throw .outOfTurn)
  match x with
  | .hash x => hashB κ K wide (x.1, x.2.1)
  | .link j c old => do
    let s ← get
    if ¬ (j ∉ p.C ∧ Formed p c ∧ (show Bytes from pub j) ∈ c.keys ∧ (∀ o ∈ old, Formed p o) ∧ s.seeds.length < K) then return throw .outOfTurn
    let u ← purposeT κ K wide c
    let ok ← old.elim (pure True) (validT κ K wide)
    let parent ← old.elim (pure (zeros 64)) (recordT κ K wide)
    if ¬ (ok ∧ c.parent = parent ∧ s.state.slot j u = none) then return throw .outOfTurn
    let above ← old.elim (pure none) fun o => (fun v => some (digestOf v, (sheet κ K o).links)) <$> purposeT κ K wide o
    let o ← moveT κ K (.draw j c.label (digestOf c.origin) above c.f c.T c.keys)
    let some ek := o.ek | no
    let _ ← noteSig κ K wide 3 (u ++ (show Bytes from ek))
    modify fun s => { s with seeds := s.seeds ++ [(j, u, (show Bytes from ek))] }
    pure (pure ((show Bytes from ek) ++ sigBytes' κ K (o.sigs j)))
  | .join j c job => do
    let s ← get
    if ¬ (Formed p c ∧ s.shades.length < p.procs) then return throw .outOfTurn
    let some a := s.state.slot j (← purposeT κ K wide c) | no
    let held := s.state.held a; let task := job.task c wide (held.map (·.held)); let i := c.keys.idxOf (show Bytes from pub j) + 1
    if ¬ ((∀ d ∈ task.target, Formed p d) ∧ job.name = held.map (·.held.name)) then return throw .outOfTurn
    let ok ← taskT κ K wide task
    let here ← recordT κ K wide c
    let same ← held.elim (pure True) fun h => (· = here) <$> recordT κ K wide h.record
    if ¬ (ok ∧ same ∧ i ∈ c.all ∧ ∃ e ∈ s.seeds[a]?, e.2.2 = c.linkKey i) then return throw .outOfTurn
    for d in c :: task.target.toList do
      let _ ← d.all.mapM fun l => noteKept κ K wide 9 (d.linkKey l)
    let name ← taskNameT κ K wide task
    let new := task.target.getD c
    let o ← moveT κ K (.start j (typedJob task) (sheet κ K new) (linkSigs κ K (com new) new))
    let some (v, e) := o.hello | no
    let hello := digestBytes v ++ (show Bytes from e)
    let _ ← noteSig κ K wide 12 (name ++ byte i :: hello)
    modify fun s => { s with shades := s.shades ++
      [⟨s.shades.length, i, j, a, com c, com new, job, task, name, hello, 0, ⟨zeros 64, [], [], [], c.f, 0⟩, .hello, none, zeros 32, none⟩] }
    pure (pure (hello ++ sigBytes' κ K (o.sigs j)))
  | .deliver n b => if 2 ^ 62 ≤ b.length then no else deliverT κ K wide H E Ends n b
  | .approve n ctx m => do
    let s ← get
    if 2 ^ 62 ≤ ctx.length + m.length then return throw .outOfTurn
    let some x := s.shades[n]? | no
    let .sign name .. := x.job | no
    if (s.state.stored id x.party name).isNone then return throw .outOfTurn
    if ctx.length ≤ 255 then do
      let _ ← moveT κ K (.approve n (formatted ctx m))
      let d ← dig κ K wide 20 (formatted ctx m)
      setShade κ K { x with approved := some d }
    else setShade κ K { x with approved := none }
    pure (pure [])
  | .endorse j r k m => do
    if j ∈ p.C ∨ r.length ≠ 64 ∨ ¬ Ends k.1 ∨ 2 ^ 62 ≤ m.length then return throw .outOfTurn
    let _ ← noteSig κ K wide 21 (r ++ (← keyNameT κ K wide k.1 k.2) ++ m)
    let o ← moveT κ K (.endorse j (digestOf r) k m)
    pure (pure (sigBytes' κ K (o.sigs j)))
  | .receive j c old next b counts => do
    let s ← get
    if ¬ (b.length < 2 ^ 62 ∧ 128 ≤ b.length ∧ Formed p c ∧ Formed p next ∧ (c.keys.countP fun k => ∀ l ∉ p.C, (show Bytes from pub l) ≠ k) ≤ c.f ∧
        Ends old.rho) then
      return throw .outOfTurn
    let name ← noteKept κ K wide 5 (b.take 64 ++ cut b 64 64 ++ (← noteKept κ K wide 4 (List.ofFn old.rho ++ pack (List.ofFn old.t))))
    if s.state.had id j name then return throw .outOfTurn
    let some a := s.state.slot j (← purposeT κ K wide next) | no
    let task := (Job.reshare old.name next counts).task c wide (some old); let i := next.keys.idxOf (show Bytes from pub j) + 1
    if ¬ ((← taskT κ K wide task) ∧ i ∈ next.all ∧ (s.state.held a).isNone ∧ ∃ e ∈ s.seeds[a]?, e.2.2 = next.linkKey i) then return throw .notApproved
    let some givers := parties b 128 c.all | pure (throw .malformed)
    let n := next.keys.length
    if b.length ≠ 129 + givers.length * (1 + (64 * n + sigBytes + kemBytes + packedLen 1280)) then return throw .malformed
    let o ← moveT κ K (.receive j (sheet κ K c) (old.rho, old.t) (sheet κ K next) (linkSigs κ K (com next) next) (digestOf (b.take 64))
      (digestOf (cut b 64 64)) (giftsIn κ K (com c) n givers b) (byte counts.1, byte counts.2))
    if ¬ o.stored then return throw .tooFew
    let _ ← noteSig κ K wide 25 (name ++ (← recordT κ K wide next))
    modify fun s => { s with disk := s.disk ++ [⟨j, a, ⟨old.rho, old.t, name⟩, next, [], True⟩] }
    pure (pure (sigBytes' κ K (o.sigs j)))
  | .erase j name => do
    let some (_, k) := (← get).state.stored id j name | no
    modify fun s => { s with gone := k :: s.gone }
    pure (pure [])
/-- A move, with the digests signed in it kept apart from those of other moves. -/
def answerM (pub : Public p.N (primitives p κ K)) (x : Move p) : Tr p κ K x.Reply := do
  let old := (← get).twin
  modify fun s => { s with signed := [] }
  let r ← answerB κ K wide H E Ends pub x
  modify fun s => { s with twin := s.twin || old }
  pure r
def Desk.empty : Desk p := ⟨[], [], [], [], [], [], false, []⟩
/-- The run of the adversary on bytes. It gets the identity keys of the honest parties, as in the game on bytes. -/
def inner (𝒜 : Adversary p) (pub : Public p.N (primitives p κ K)) : Prog (Calls p κ K ⊕ Label × Input) (Inner p κ K) ((Bytes × Bytes × Sig) × Desk p) :=
  (𝒜 fun j => if j ∈ p.C then [] else pub j).serve (fun x s => answerM κ K wide H E Ends pub x s) .empty
/-- The translator, with its private table drawn as it is read. -/
def translator (𝒜 : Adversary p) : Records.Typed.Adversary p (primitives p κ K) := fun pub =>
  (fun y : (Bytes × Bytes × Sig) × Desk p => (digestOf y.1.1, y.1.2)) <$>
    aside (V' := fun x : Label × Input => x.1.Out) (fun x => unif x.1.Out) (inner κ K wide H E Ends 𝒜 pub)
end Gyre.Party.Many
