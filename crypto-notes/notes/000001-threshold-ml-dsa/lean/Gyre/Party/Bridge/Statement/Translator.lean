import Gyre.Party.Bridge.Statement.Codec
import Gyre.Party.Bridge.Statement.Drawn
/-! # The translator: the adversary on bytes as an adversary of the party with typed inputs

The translator runs the adversary on bytes. It answers a query of the oracle on bytes from the typed oracle when the bytes are
a typed input, and from a private table otherwise. It keeps the public part of each member: the phase, the batch, the view, the
lock and the last two statements. Each message to a member becomes one or more moves of `Gyre.Keyed.Typed`, and the reply is
written back as bytes. What the code computes from public data alone, the translator computes itself.

It runs the adversary once, rewinds nothing, and programs only the cells of disclosed seeds. `decode` picks the one typed input behind
public bytes, and `interp` is the polynomial through `f + 1` public points. Costs that no claim counts: a cell of the private table is
drawn whole (`2 ^ 25` values for four labels), `disclosed` scans a list at each call, and `skeleton` runs the public program again at
each frame. The fields `twin`, `signed` and `kept` serve the proof and steer no reply. -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Classical Finset
open Gyre.Engine (Setup Party Rows Ext Event Plan)
open Gyre.Keyed (Key Digest Long Primitives Proofs Sigs Public Tags)
open Gyre.Keyed.Typed (In Sent Head Parcel Use Hellos)
abbrev TMove := Gyre.Keyed.Typed.Move

variable {p : Setup} (κ : Fixed)
abbrev Calls (p : Setup) (κ : Fixed) := In p (prims κ) ⊕ TMove p (prims κ)
abbrev Replies (p : Setup) (κ : Fixed) := Two (In.Out (p := p) (π := prims κ)) (fun _ : TMove p (prims κ) => Sent p (prims κ))
/-- The public part of a running member: the dealers, the view, the lock, the count of openings, the vote, its own shares of the
last opening it released, its last two statements with their texts, the events and the halt. The field `zero` stays empty, and nothing reads it. -/
structure Pub (p : Setup) where
  (D : List ℕ) (view : Bytes) (locked : Bool) (shown : ℕ) (vote : Vote) (own : List Fq) (zero : List ℕ)
  (stated earlier : Option Bytes) (events : Engine.View p) (text earlierText : Bytes) (halted : Bool)
inductive Stage (p : Setup)
  | hello | dealt (header : Bytes) | objected (missing : List ℕ) (test : Bytes) | running (r : Pub p)
/-- The public part of a member and the seed that the translator draws for it and shows at disclosure, with its number among the processes of the game below. -/
structure Shade (p : Setup) where
  (n : ℕ) (me : ℕ) (party : Party p) (job : Job) (task : Task) (name : Bytes) (hello : Bytes) (seen : ℕ) (batch : Batch) (phase : Stage p)
  (approved : Option Bytes) (seed : Bytes) (stored : Option (Bytes × Rho × Vec 6 Fq × Bytes))
structure Desk (p : Setup) where
  (linked : List ℕ) (record : Option Committee) (shades : List (Shade p))
  (disk : List (ℕ × Bytes × Rho × Vec 6 Fq)) (opened : List (Bytes × Bytes × ℕ × List Bytes × List Bytes)) (procs : ℕ)
  (signed : List (Bytes × Bytes)) (twin : Bool) (kept : List (Bytes × Bytes))
/-- The translator also calls a private table on bytes. -/
abbrev Inner (p : Setup) (κ : Fixed) := Two (Replies p κ) fun x : Label × Input => x.1.Out
abbrev Tr (p : Setup) (κ : Fixed) := StateT (Desk p) (Prog (Calls p κ ⊕ Label × Input) (Inner p κ))
def askT (x : In p (prims κ)) : Tr p κ x.Out := StateT.lift (call (R := Inner p κ) (.inl (.inl x)))
def moveT (mv : TMove p (prims κ)) : Tr p κ (Sent p (prims κ)) := StateT.lift (call (R := Inner p κ) (.inl (.inr mv)))
def drawT {α : Type} [Fintype α] [Nonempty α] : Tr p κ α := StateT.lift (sample (unif α))
variable (wide : Bool)
/-- A cell of the private table. As in the code's game, an input of `2 ^ 64` bytes or more has a fixed value. -/
def fresh (x : Label × Bytes) : Tr p κ x.1.Out :=
  if h : x.2.length < 2 ^ 64 then StateT.lift (call (R := Inner p κ) (.inr (x.1, ⟨x.2, h⟩))) else pure default
/-- A typed value inside the value on bytes, the rest from the private table. -/
def lift : (y : In p (prims κ)) → (l : Label) → y.Out → l.Out → l.Out
  | .mask .., .keyMask, v, r | .mask .., .spareMask, v, r | .half .., .padHalf, v, r | .tagKey .., .tagKey, v, r
  | .tag .., .tag, v, r => fun i => if i.val < 32 then (bytesOf v).getD i.val 0 else r i
  | .kappa .., .keyName, v, _ | .hash _, .digest, v, _ | .hash _, .view, v, _ => fun i => (v i : Fin 256)
  | .stream .., .points, v, _ | .pad .., .pads, v, _ => v
  | .coin _, .challenge, v, r => fun k => if h : k.val < 16 then v ⟨k.val, h⟩ else r k
  | _, _, _, r => r
/-- Bytes in front of the bytes of a cell. -/
def overlay : (l : Label) → Bytes → l.Out → l.Out
  | .challenge, _, r | .points, _, r | .pads, _, r | .give, _, r => r
  | .digest, k, r | .view, k, r | .linkKemSeed, k, r | .linkCoins, k, r | .batchSeed, k, r | .nonce, k, r | .spareSeed, k, r
  | .hedgeSeed, k, r | .hedge, k, r | .signCoins, k, r | .sessionSeed, k, r | .dealtKey, k, r | .keyName, k, r | .keyMask, k, r
  | .spareMask, k, r | .spareCoins, k, r | .padHalf, k, r | .tagKey, k, r | .tag, k, r => fun i => if i.val < k.length then k.getD i.val 0 else r i
/-- The keys or coins of a disclosed seed. -/
def disclosed (s : Desk p) (l : Label) (b : Bytes) : Option Bytes :=
  (s.opened.findSome? fun y => if b.take (32 + 64 + 4) = y.1 ++ y.2.1 ++ word y.2.2.1 then
    (Drawn.party p (number (b.drop (32 + 64 + 4)))).map fun j => (if l = .dealtKey then y.2.2.2.1 else y.2.2.2.2).getD j.val []
    else none).filter fun _ => (l = .dealtKey ∨ l = .spareCoins) ∧ b.length = 32 + 64 + 8
/-- The answer to a query on bytes. -/
def hashB (x : Label × Bytes) : Tr p κ x.1.Out := do
  let r ← fresh κ x
  match disclosed (← get) x.1 x.2 with
  | some k => pure (overlay x.1 k r)
  | none => match decode κ wide x with
    | some y => (fun v => lift κ y x.1 v r) <$> askT κ y
    | none => pure r
def dig (k : ℕ) (b : Bytes) : Tr p κ Bytes := (fun v => List.ofFn fun i => v i) <$> hashB κ wide (.digest, byte k :: b)
def viewT (V : Bytes) (k : ℕ) (b : Bytes) : Tr p κ Bytes := (fun v => List.ofFn fun i => v i) <$> hashB κ wide (.view, V ++ byte k :: b)
/-- A signature by the key of party `i` in the record. -/
def Committee.sig (c : Committee) (i : ℕ) (ctx : String) (what s : Bytes) : Prop :=
  (text ctx).length ≤ 255 ∧ κ.verify (c.keys.getD (i - 1) []) (formatted (text ctx) what) s
def purposeT (c : Committee) : Tr p κ Bytes :=
  dig κ wide 1 (c.label ++ c.origin ++ c.parent ++ [byte c.f, byte c.T, byte c.keys.length] ++ c.keys.flatten)
def recordT (c : Committee) : Tr p κ Bytes := do dig κ wide 2 ((← purposeT κ wide c) ++ c.all.flatMap c.linkKey)
def keyNameT (rho : Rho) (t : Vec 6 Fq) : Tr p κ Bytes := dig κ wide 4 (List.ofFn rho ++ pack (List.ofFn t))
def taskNameT (x : Task) : Tr p κ Bytes := do
  let s ← x.sharing.elim (pure []) fun s => (s.name ++ ·) <$> keyNameT κ wide s.rho s.t
  dig κ wide 7 ([byte (match x.kind with | .keygen => 0 | .sign => 1 | .reshare => 2), byte x.attempts, byte x.atOnce, byte x.wide.toNat] ++
    (← recordT κ wide x.who) ++ s)
/-- The record is valid, as the code checks it. -/
def validT (c : Committee) : Tr p κ Prop := do
  let u ← purposeT κ wide c
  let d ← c.all.mapM fun i => dig κ wide 3 (u ++ c.linkKey i)
  pure (1 ≤ c.f ∧ 2 * c.f + 1 ≤ c.T ∧ c.T ≤ c.keys.length ∧ c.keys.length ≤ 128 ∧ c.links.length = c.keys.length ∧ c.keys.Nodup ∧
    (c.all.map c.linkKey).Nodup ∧ ∀ i ∈ c.all, (c.keys.getD (i - 1) []).length = 2592 ∧
      (c.links.getD (i - 1) []).length = kemBytes + sigBytes ∧ κ.validKey (c.linkKey i) ∧
      Committee.sig κ c i "gyre/link" (d.getD (c.all.idxOf i) []) ((c.links.getD (i - 1) []).drop kemBytes))
def sigBytes' (σ : Option (prims κ).sig.Sig) : Bytes := (σ.map fun s => (show Bytes from s)).getD (zeros sigBytes)
/-- The digest of a text that an honest party signs in this move, or of a link key at a join. Two texts with one digest in one move would get the same coins in the
code, so the translator marks them. -/
def noteSig (k : ℕ) (b : Bytes) : Tr p κ Bytes := do
  let y ← dig κ wide k b
  let t := byte k :: b
  modify fun s => if t.length < 2 ^ 64 then
    { s with signed := (t, y) :: s.signed, twin := s.twin || decide (∃ e ∈ s.signed, e.1 ≠ t ∧ e.2 = y) } else s
  pure y
/-- A digest that names a key or a sharing. Its text is kept across moves, and two texts with one digest are marked. -/
def noteKept (k : ℕ) (b : Bytes) : Tr p κ Bytes := do
  let y ← dig κ wide k b
  let t := byte k :: b
  modify fun s => if t.length < 2 ^ 64 then
    { s with kept := (t, y) :: s.kept, twin := s.twin || decide (∃ e ∈ s.kept, e.2 = y ∧ e.1 ≠ t) } else s
  pure y

/-! ## What the code checks on public data -/
def objectionsT (c : Committee) (within : List ℕ) (b : Bytes) (i : ℕ) : Tr p κ (Option (List (ℕ × ℕ))) := do
  let l := (List.range ((b.length - i) / (2 + sigBytes))).map fun k => cut b (i + k * (2 + sigBytes)) (2 + sigBytes)
  let pair (r : Bytes) : ℕ × ℕ := ((r.getD 0 0).val, (r.getD 1 0).val)
  let d ← l.mapM fun r => dig κ wide 11 (c.linkKey (pair r).1 ++ c.keys.getD ((pair r).2 - 1) [])
  pure (if i ≤ b.length ∧ (b.length - i) % (2 + sigBytes) = 0 ∧ (l.map fun r => 256 * (pair r).1 + (pair r).2).Pairwise (· < ·) ∧
      ∀ k < l.length, let r := l.getD k []; (pair r).1 ≠ (pair r).2 ∧ (pair r).1 ∈ within ∧ (pair r).2 ∈ within ∧
        Committee.sig κ c (pair r).1 "gyre/objection" (d.getD k []) (r.drop 2)
    then some (l.map pair) else none)
/-- The batch that a first message names, as the code reads it, with its name. -/
def batchT (x : Task) (b : Bytes) : Tr p κ (Option Batch) := do
  let some listed := parties b 0 x.who.all | pure none
  let m := listed.length; let size := helloHead + sigBytes; let stop := 1 + m * (1 + size)
  let hello (k : ℕ) := cut b (1 + m + k * size) size
  let some objs ← objectionsT κ wide x.who listed b stop | pure none
  let name ← taskNameT κ wide x
  let d ← (List.range m).mapM fun k => dig κ wide 12 (name ++ byte (listed.getD k 0) :: (hello k).take helloHead)
  if x.who.T ≤ m ∧ m ≤ x.who.T + x.who.f ∧ ∀ k < m, κ.validKey (cut (hello k) 64 kemBytes) ∧
      Committee.sig κ x.who (listed.getD k 0) "gyre/hello" (d.getD k []) ((hello k).drop helloHead) then
    let sid ← dig κ wide 13 (name ++ b.take (1 + m) ++ heads b (1 + m) m helloHead size ++ heads b stop objs.length 2 (2 + sigBytes))
    pure (some ⟨sid, listed, (List.range m).map fun k => cut (hello k) 64 kemBytes, objs, x.who.f, x.rows m + 16⟩)
  else pure none
/-- The header parses, and the parcel has its form and the digest that the header names. -/
def fitsT (B : Batch) (i l : ℕ) (header parcel : Bytes) : Tr p κ Prop := do
  let d ← dig κ wide 16 parcel
  pure (header.length = B.headerLen ∧ (unpack header (64 * B.listed.length) (16 * (B.f + 1))).isSome ∧
    parcel.length = B.parcelLen i l ∧ d = cut header (64 * B.listed.idxOf l) 64 ∧ (l ∉ B.seeded i → (unpack parcel parcelHead B.len).isSome))
variable (x : Shade p)
def signedHeader (B : Batch) (D : List ℕ) (b : Bytes) (k : ℕ) : Bytes := cut b (1 + D.length + k * (B.headerLen + sigBytes)) (B.headerLen + sigBytes)
def parcelAt (B : Batch) (me : ℕ) (D : List ℕ) (k : ℕ) : ℕ :=
  1 + D.length * (1 + B.headerLen + sigBytes) + ((D.take k).map (B.parcelLen · me)).sum
def parcelOf (B : Batch) (me : ℕ) (D : List ℕ) (b : Bytes) (k : ℕ) : Bytes := cut b (parcelAt B me D k) (B.parcelLen (D.getD k 0) me)
/-- The dealers and the request of a test whose lengths, digests and signatures hold, as the code checks them. -/
def wellFormedT (header b : Bytes) : Tr p κ (Option (List ℕ × Request)) := do
  let B := x.batch
  let some D := parties b 0 B.listed | pure none
  let some req := request b (parcelAt B x.me D D.length) D B.f | pure none
  let ok ← (List.range D.length).mapM fun k => do
    let i := D.getD k 0; let h := (signedHeader B D b k).take B.headerLen
    let f ← if i = x.me then pure (h = header) else fitsT κ wide B i x.me h (parcelOf B x.me D b k)
    let d ← dig κ wide 14 (B.sid ++ byte i :: h)
    pure (f ∧ Committee.sig κ x.task.who i "gyre/header" d ((signedHeader B D b k).drop B.headerLen))
  pure (if x.task.who.T ≤ D.length ∧ x.me ∈ D ∧ (x.task.kind = .sign → x.task.fit ((B.len - 16) * (D.length - B.f)) ≠ 0) ∧
    ∀ k < D.length, ok.getD k False then some (D, req) else none)

/-! ## Between bytes and typed values -/
def parcelBytes (w : Parcel (prims κ)) : Bytes := (show Bytes from w.ct) ++ bytesOf w.c ++ digestBytes w.kappa ++ pack w.item
def headOf (B : Batch) (h : Bytes) : Head p :=
  ⟨(List.range B.listed.length).map fun k => digestOf (cut h (64 * k) 64),
    fun k => let v := (unpack h (64 * B.listed.length) (16 * (p.f + 1))).getD []; fun e => v.getD (16 * k.val + e.val) 0⟩
def parcelIn (B : Batch) (i me : ℕ) (b : Bytes) : Parcel (prims κ) :=
  ⟨b.take kemBytes, keyOf (cut b kemBytes 32), digestOf (cut b sealBytes 64),
    if me ∈ B.seeded i then [] else (unpack b parcelHead B.len).getD []⟩
def setOf (l : List ℕ) : Finset (Party p) := {j | num j ∈ l}
def hellosOf (B : Batch) (b : Bytes) : Hellos p (prims κ) := fun l =>
  let m := B.listed.length; let k := B.listed.idxOf (num l); let hello := cut b (1 + m + k * (helloHead + sigBytes)) helloHead
  if num l ∈ B.listed then some (digestOf (hello.take 64), (show (prims κ).kem.EK from cut hello 64 kemBytes)) else none
def typedJob (x : Task) : Gyre.Keyed.Typed.Job :=
  match x.kind, x.sharing with | .sign, some s => .sign (digestOf s.name) (x.atOnce - 1) x.attempts | _, _ => .keygen
def sharingKey (x : Task) : Rho × Vec 6 Fq := (x.sharing.map fun s => (s.rho, s.t)).getD (0, 0)

variable (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
/-- Where the member stands in its program, on public data alone. -/
def skeleton (x : Shade p) (r : Pub p) : Plan Fq × Bool := if r.halted then (.stop, false) else
  (Engine.program x.task.suite H E ((x.batch.len - 16) * (r.D.length - x.batch.f)) 0 0
    ((typedJob x.task).task (p := p) (sharingKey x.task).1 (sharingKey x.task).2)).run r.events
def statusT (n : ℕ) : Tr p κ (Sent p (prims κ)) := moveT κ (.status n)
def setShade (x : Shade p) : Tr p κ Unit := modify fun s => { s with shades := s.shades.set x.n x }
/-- Tags for each other dealer, in order. A dealer whose key failed gets a tag under the zero key, as in the code. -/
def tagsT (x : Shade p) (r : Pub p) (y : Bytes) (τ : Tags p) : Tr p κ Bytes :=
  (fun l => l.flatten) <$> (r.D.filter (· ≠ x.me)).mapM fun l => match (Drawn.party p l).bind τ with
    | some k => pure (bytesOf k)
    | none => do
      let tk ← hashB κ wide (.tagKey, zeros 32 ++ x.batch.sid ++ word l ++ word x.me)
      (fun v => (List.ofFn fun i => v i).take 32) <$> hashB κ wide (.tag, (List.ofFn fun i => tk i).take 32 ++ x.batch.sid ++ word x.me ++ word l ++ y)
def statementText (x : Shade p) (r : Pub p) (kind : ℕ) (body : Bytes) : Bytes :=
  byte kind :: x.batch.sid ++ (if kind = 7 then zeros 64 else r.view) ++ body
def statementT (x : Shade p) (r : Pub p) (kind : ℕ) (body : Bytes) : Tr p κ Bytes := dig κ wide 17 (statementText x r kind body)
def echoKind (r : Pub p) : ℕ := if r.locked then 3 else 1
def showKind (r : Pub p) : ℕ := if r.locked then 3 + r.shown else 2
/-- The view and events that the typed process shows. -/
def refresh (x : Shade p) (r : Pub p) : Tr p κ (Pub p × Bool) := do
  let o ← statusT κ x.n
  pure (match o.seen with
    | some (rest, V) => ({ r with events := rest, view := digestBytes V, halted := o.halted }, o.halted)
    | none => ({ r with halted := o.halted }, o.halted))
/-- The groups of the requested blocks, in the form of the typed move. -/
def groupsOf (req : Request) : ℕ → Option (Finset (Party p)) := fun k =>
  if k + 1 ∈ req.blocks then some (setOf (req.group p.f (k + 1))) else none
/-- Enters nodes of the program until one needs a message, and replies as the code does. It runs on fuel, 64 at each call, spends one unit for each challenge,
and replies with a complaint when none is left. Programs of the code's tasks take at most 60 challenges in a row. -/
def enterT (x : Shade p) (last : Bool) (req : Request) : ℕ → Pub p → Tr p κ Bytes
  | 0, _ => pure [3]
  | fuel + 1, r0 => do
    let (r, halted) ← refresh κ x r0
    let (c, locked) := skeleton H E x r
    let r := { r with locked }
    let done (out : Bytes) (r : Pub p) : Tr p κ Bytes := do setShade κ { x with phase := .running r }; pure out
    if halted then return ← done [if locked then 7 else 3] r
    match c with
    | .coin _ => do let _ ← moveT κ (.coin x.n); enterT x last req fuel r
    | .sum v _ => if ¬ last then done [2] r else do
      let o ← moveT κ (.parts x.n (groupsOf req))
      let n := v.length; let m := r.D.length
      let part := req.blocks.flatMap fun b => if x.me ∈ req.group p.f b then (o.values.take (b * n / m)).drop ((b - 1) * n / m) else []
      done (2 :: pack part) r
    | .echo _ => do
      let o ← moveT κ (.vouch x.n)
      let y ← statementT κ wide x r (echoKind r) (zeros 64)
      let t ← tagsT κ wide x r y o.tags
      done (4 :: t) { r with stated := some y, earlier := r.stated, text := statementText x r (echoKind r) (zeros 64), earlierText := r.text }
    | .show v note _ => do
      let r := { r with shown := if ¬ r.locked then 0 else if note = [] then r.shown + 1 else 1 }
      let o ← moveT κ (.release x.n)
      let body ← dig κ wide 19 (pack o.values)
      let y ← statementT κ wide x r (showKind r) body
      let t ← tagsT κ wide x r y o.tags
      done (5 :: pack o.values ++ t) { r with
        stated := some y, earlier := r.stated, own := o.values, text := statementText x r (showKind r) body, earlierText := r.text }
    | .tell _ _ => do
      let o ← moveT κ (.release x.n)
      let (r, _) ← refresh κ x r
      done (10 :: pack o.values) r
    | .ask _ => done [7] r
    | .store rho t _ => do
      let name ← noteKept κ wide 5 (x.batch.sid ++ r.view ++ (← noteKept κ wide 4 (List.ofFn rho ++ pack (List.ofFn t))))
      if ¬ Ends rho then done [7] r else do
        let d ← noteSig κ wide 6 (x.name ++ (PK.of (rho, E rho) t).encode ++ name)
        let o ← moveT κ (.certify x.party (digestOf d))
        setShade κ { x with phase := .running r, stored := some (name, rho, t, 7 :: sigBytes' κ (o.sigs x.party)) }
        pure [7]
    | _ => done [if locked then 7 else 3] r

/-! ## Messages to a member -/
def proofsOf (D : List ℕ) (b : Bytes) (i : ℕ) : Option (List (ℕ × Bytes)) := do
  let l ← parties b i D
  let size ← [32, sigBytes].find? fun size => b.length = i + 1 + (1 + size) * l.length
  some (l.mapIdx fun k j => (j, cut b (i + 1 + l.length + size * k) size))
/-- The proofs of a list, in the form of the typed moves. -/
def proofsIn (l : List (ℕ × Bytes)) : Proofs p (prims κ) := fun i => (l.find? (·.1 = num i)).map fun a =>
  if a.2.length = 32 then .inl (keyOf a.2) else .inr (show (prims κ).sig.Sig from a.2)
/-- The polynomial of degree at most `f` through place `c` of the vectors at the points. -/
def interp (pts : List ℕ) (vals : List (List Fq)) (c : ℕ) : Engine.Poly p :=
  epsilon fun q => ∀ k < pts.length, ∑ e, q e * (pts.getD k 0 : Fq) ^ e.val = (vals.getD k []).getD c 0
/-- The code's abort for too few proofs or no approval. -/
def soft : Except Abort Bytes := throw .tooFew
/-- Each valid objection against the member gets a fresh encapsulation of the same key. -/
def answerT (x : Shade p) (b : Bytes) : Tr p κ (Except Abort Bytes) := do
  let some c := (← get).record | pure (throw .outOfTurn)
  let some l ← objectionsT κ wide c x.batch.listed b 0 | pure (throw .malformed)
  let out ← (l.filter (·.2 = x.me)).mapM fun a => do
    let k := l.idxOf a
    match Drawn.party p a.1 with
    | some by' => do
      let o ← moveT κ (.answer x.n by' (show (prims κ).sig.Sig from (cut b (k * (2 + sigBytes)) (2 + sigBytes)).drop 2))
      pure ((o.ct.map fun ct => (show Bytes from ct)).getD [] ++ (o.keys.head?.map bytesOf).getD [])
    | none => pure []
  pure (pure (12 :: out.flatten))
def runT (x : Shade p) (last : Bool) (r : Pub p) (kind : ℕ) (b : Bytes) : Tr p κ (Except Abort Bytes) := do
  let (c, _) := skeleton H E x r
  let asked (i : ℕ) : Option Request := request b i r.D x.batch.f
  let go (r : Pub p) (req : Request) : Tr p κ (Except Abort Bytes) := pure <$> enterT κ wide H E Ends x last req 64 r
  let events := r.events.length
  let moved : Tr p κ Bool := do let (r', _) ← refresh κ x r; pure (events < r'.events.length)
  match kind, r.locked, c with
  | 11, false, _ => answerT κ wide x b
  | 12, false, c => do
    let some l := parties b 0 x.batch.listed | pure (throw .malformed)
    match c with
    | .sum v _ => match asked (1 + l.length * (1 + sealBytes)) with
      | some req => if ¬ last then pure (pure [2]) else do
        let o ← moveT κ (.parts x.n (groupsOf req))
        pure (pure (2 :: pack ((req.blocks.flatMap fun k => if x.me ∈ req.group p.f k then
          (o.values.take (k * v.length / r.D.length)).drop ((k - 1) * v.length / r.D.length) else []))))
      | none => pure (throw .malformed)
    | .echo _ => do
      let o ← moveT κ (.vouch x.n)
      let y ← statementT κ wide x r 1 (zeros 64)
      let t ← tagsT κ wide x r y o.tags
      setShade κ { x with phase := .running { r with
        stated := some y, earlier := r.stated, text := statementText x r 1 (zeros 64), earlierText := r.text } }
      pure (pure (4 :: t))
    | .show .. => pure (throw .outOfTurn)
    | _ => pure (pure [3])
  | 3, false, .sum v _ => match unpack b 0 v.length, asked (packedLen v.length) with
    | some o, some req => do let _ ← moveT κ (.sums x.n o); go r req
    | _, _ => pure (throw .malformed)
  | 4, false, .sum v _ => match asked 0 with
    | some req => if ¬ last then pure (pure [2]) else do
      let o ← moveT κ (.parts x.n (groupsOf req))
      pure (pure (2 :: pack ((req.blocks.flatMap fun k => if x.me ∈ req.group p.f k then
        (o.values.take (k * v.length / r.D.length)).drop ((k - 1) * v.length / r.D.length) else []))))
    | none => pure (throw .malformed)
  | 5, _, .echo _ => match proofsOf r.D b 0 with
    | some l => do let _ ← moveT κ (.pass x.n (proofsIn κ l)); if ← moved then go r ⟨[], []⟩ else pure soft
    | none => pure soft
  | 6, _, .show v _ _ => do
    let f := x.batch.f; let n := v.length
    let some base := parties b 0 r.D | pure soft
    if base.length ≠ f ∨ x.me ∈ base then return soft
    let some l := proofsOf r.D b (1 + f + f * packedLen n) | pure soft
    let some u := (List.range f).mapM fun k => unpack b (1 + f + k * packedLen n) n | pure soft
    let P := (List.range n).map fun c => interp (p := p) (base ++ [x.me]) (u ++ [r.own]) c
    let _ ← moveT κ (.take x.n P (proofsIn κ l))
    if ← moved then go r ⟨[], []⟩ else pure soft
  | 7, true, .ask _ => do
    if x.approved ≠ some (← dig κ wide 20 b) then return soft
    let _ ← moveT κ (.message x.n b none)
    pure <$> enterT κ wide H E Ends { x with approved := none } last ⟨[], []⟩ 64 r
  | 10, true, .ask _ => do
    let some s := x.task.sharing | pure soft
    let some l := parties b 0 x.task.who.all | pure soft
    let stop := 1 + l.length * (1 + sigBytes)
    if ¬ (l.length = x.task.who.T ∧ stop < b.length ∧ Member.IsRequest (b.drop stop)) then return soft
    let σ : Sigs p (prims κ) := fun i => if num i ∈ l then some (show (prims κ).sig.Sig from cut b (1 + l.length + l.idxOf (num i) * sigBytes) sigBytes) else none
    let _ ← moveT κ (.message x.n (b.drop stop) (some σ))
    if ← moved then go r ⟨[], []⟩ else pure soft
  | 8, false, _ => do
    let o ← moveT κ (.vote x.n)
    let y ← statementT κ wide x r 7 (zeros 64)
    let t ← tagsT κ wide x r y o.tags
    setShade κ { x with phase := .running { r with
      vote := .cast, halted := true, stated := some y, earlier := r.stated, text := statementText x r 7 (zeros 64), earlierText := r.text } }
    pure (pure (4 :: t))
  | _, _, _ => pure (throw .outOfTurn)

/-- After a test: objections, or the start of the program. -/
def afterTest (x : Shade p) (last : Bool) (test : Bytes) (D : List ℕ) (req : Request) (o : Sent p (prims κ)) : Tr p κ (Except Abort Bytes) := do
  let late := D.filter fun i => ((Drawn.party p i).bind o.sigs).isSome
  if late ≠ [] then do
    setShade κ { x with phase := .objected late test }
    let some c := (← get).record | pure (throw .outOfTurn)
    let _ ← late.mapM fun i => noteSig κ wide 11 (c.linkKey x.me ++ c.keys.getD (i - 1) [])
    pure (pure (11 :: late.flatMap fun i => byte x.me :: byte i :: sigBytes' κ ((Drawn.party p i).bind o.sigs)))
  else pure <$> enterT κ wide H E Ends x last req 64 ⟨D, [], false, 0, .none, [], [], none, none, [], [], [], false⟩
/-- The typed form of a test message. -/
def testOf (x : Shade p) (D : List ℕ) (b : Bytes) : Finset (Party p) × (Party p → Option (Head p)) × (Party p → Option (Parcel (prims κ))) ×
    Sigs p (prims κ) :=
  let B := x.batch; let k (i : Party p) := D.idxOf (num i)
  (setOf D, fun i => if num i ∈ D then some (headOf B ((signedHeader B D b (k i)).take B.headerLen)) else none,
    fun i => if num i ∈ D ∧ num i ≠ x.me then some (parcelIn κ B (num i) x.me (parcelOf B x.me D b (k i))) else none,
    fun i => if num i ∈ D then some (show (prims κ).sig.Sig from (signedHeader B D b (k i)).drop B.headerLen) else none)
/-- One message, by its first byte and its body. -/
def handleT (x : Shade p) (last : Bool) (kind : ℕ) (b : Bytes) : Tr p κ (Except Abort Bytes) := do
  let some c := (← get).record | pure (throw .outOfTurn)
  match kind, x.phase with
  | 1, .hello => do
    let some B ← batchT κ wide x.task b | pure (throw .malformed)
    if x.me ∉ B.listed ∨ cut b (1 + B.listed.length + B.listed.idxOf x.me * (helloHead + sigBytes)) helloHead ≠ x.hello.take helloHead then
      return throw .malformed
    let m := B.listed.length; let size := helloHead + sigBytes
    let hs : Sigs p (prims κ) := fun l => if num l ∈ B.listed then
      some (show (prims κ).sig.Sig from (cut b (1 + m + B.listed.idxOf (num l) * size) size).drop helloHead) else none
    let os : Party p → Sigs p (prims κ) := fun l i => let k := B.objections.idxOf (num l, num i)
      if (num l, num i) ∈ B.objections then some (show (prims κ).sig.Sig from (cut b (1 + m * (1 + size) + k * (2 + sigBytes)) (2 + sigBytes)).drop 2) else none
    let o ← moveT κ (.deal x.n (hellosOf κ B b) hs os)
    let some (h, w) := o.head | pure (throw .malformed)
    let σ ← drawT κ (α := Seed32)
    setShade κ { x with batch := B, phase := .dealt (Head.bytes h), seed := List.ofFn σ }
    let _ ← noteSig κ wide 14 (B.sid ++ byte x.me :: Head.bytes h)
    let sg := sigBytes' κ (o.sigs x.party)
    pure (pure (1 :: Head.bytes h ++ sg ++ (B.listed.flatMap fun l => (((Drawn.party p l).bind w).map (parcelBytes κ)).getD [])))
  | 2, .dealt header => do
    let some (D, req) ← wellFormedT κ wide x header b | pure (throw .malformed)
    let (D', h, w, s) := testOf κ x D b
    let o ← moveT κ (.test x.n D' h w s fun _ => none)
    afterTest κ wide H E Ends x last b D req o
  | 11, .objected .. => answerT κ wide x b
  | 12, .objected missing test => do
    let some l := parties b 0 x.batch.listed | pure (throw .malformed)
    let some D := parties test 0 x.batch.listed | pure (throw .malformed)
    let some req := request b (1 + l.length * (1 + sealBytes)) D x.batch.f | pure (throw .malformed)
    if l ≠ missing then return throw .malformed
    let (D', h, w, s) := testOf κ x D test
    let a : Party p → Option ((prims κ).kem.CT × Key) := fun i => if num i ∈ l then
      let sl := cut b (1 + l.length + l.idxOf (num i) * sealBytes) sealBytes; some (sl.take kemBytes, keyOf (cut sl kemBytes 32)) else none
    let o ← moveT κ (.test x.n D' h w s a)
    afterTest κ wide H E Ends x last test D req o
  | _, .running r => match r.vote with
    | .none => runT κ wide H E Ends x last r kind b
    | .cast => if kind ≠ 9 then pure (throw .outOfTurn) else match proofsOf r.D b 0 with
      | some l => do
        let o ← moveT κ (.disclose x.n (proofsIn κ l))
        if o.keys = [] then return soft
        modify fun s => { s with opened := (x.seed, x.batch.sid, x.me, (o.keys.take p.N).map bytesOf, (o.keys.drop p.N).map bytesOf) :: s.opened }
        setShade κ { x with phase := .running { r with vote := .disclosed } }
        pure (pure (6 :: x.seed))
      | none => pure soft
    | .disclosed => pure (throw .outOfTurn)
  | _, _ => pure (throw .outOfTurn)
/-- A signature on one of the last two statements that the member has tagged. -/
def attestT (x : Shade p) (b : Bytes) : Tr p κ (Except Abort Bytes) := do
  if b.length ≠ 65 ∨ b.head? ≠ some 13 then return throw .malformed
  let .running r := x.phase | pure (throw .outOfTurn)
  if r.stated ≠ some b.tail ∧ r.earlier ≠ some b.tail then return throw .outOfTurn
  let _ ← noteSig κ wide 17 (if r.stated = some b.tail then r.text else r.earlierText)
  let o ← moveT κ (.attest x.n (digestOf b.tail))
  pure (pure (14 :: sigBytes' κ (o.sigs x.party)))
/-- The frames of a delivery, as the code reads them. -/
def framesT : ℕ → ℕ → Except Abort Bytes → Bytes → Tr p κ (Except Abort Bytes)
  | fuel + 1, n, last, b@(_ :: _) => do
    let some x := (← get).shades[n]? | pure last
    let num := number (b.take 4); let len := number (cut b 4 4); let m := cut b 8 len
    if b.length < 9 ∨ len = 0 ∨ b.length < 8 + len then return throw .malformed
    if num = 2 ^ 32 - 1 then return ← attestT κ wide x m
    if x.seen < num ∨ num = 2 ^ 32 - 2 then return throw .malformed
    if num < x.seen then return ← framesT fuel n last (b.drop (8 + len))
    match ← handleT κ wide H E Ends x (b.length = 8 + len) (m.headD 0).val m.tail with
    | .ok reply => do
      modify fun s => { s with shades := s.shades.modify n fun y => { y with seen := y.seen + 1 } }
      framesT fuel n (pure reply) (b.drop (8 + len))
    | .error e => pure (throw e)
  | _, _, last, _ => pure last
def deliverT (n : ℕ) (b : Bytes) : Tr p κ (Except Abort Bytes) := do
  let some x₀ := (← get).shades[n]? | pure (throw .outOfTurn)
  let y ← (match ← framesT κ wide H E Ends b.length n (if b = [] then pure (9 :: word x₀.seen) else throw .outOfTurn) b with
    | .error .tooFew | .error .notApproved => (fun s => pure (13 :: word ((s.shades[n]?.map (·.seen)).getD 0))) <$> get
    | y => pure y : Tr p κ _)
  let s ← get
  let some x := s.shades[n]? | pure y
  setShade κ { x with stored := none, job := x₀.job }
  match x.stored with
  | some (name, rho, t, cert) => if (s.disk.find? (·.1 = x.me)).isSome then pure y else do
      modify fun s => { s with disk := s.disk ++ [(x.me, name, rho, t)] }
      pure (pure cert)
  | none => pure y

/-! ## The moves of the game on bytes -/
variable (ids : List Bytes)
/-- The answer to a move of the adversary on bytes. -/
def answerB (keys : Public p.N (prims κ)) : (x : Party.Move) → Tr p κ x.Reply
  | .hash x => hashB κ wide (x.1, x.2.1)
  | .link i purpose => do
    let s ← get
    let some j := Drawn.party p i | pure (throw .outOfTurn)
    if j ∈ p.C ∨ i ∈ s.linked ∨ 2 ^ 62 ≤ purpose.length then return throw .outOfTurn
    let _ ← noteSig κ wide 3 (purpose ++ (show Bytes from (keys j).2))
    let o ← moveT κ (.link j purpose)
    modify fun s => { s with linked := i :: s.linked }
    pure (pure ((show Bytes from (keys j).2) ++ sigBytes' κ (o.sigs j)))
  | .record c => do
    let s ← get
    if ¬ (s.record = none ∧ c.keys.length = p.N ∧ c.T = p.T ∧ c.f = p.f ∧ c.label.length = 32 ∧ (c.origin.length = 64 ∧ c.parent.length = 64) ∧
      ∀ i, Honest p i → i ∈ s.linked ∧ ∃ j ∈ Drawn.party p i, c.keys.getD (i - 1) [] = (show Bytes from (keys j).1)) then return throw .outOfTurn
    let u ← purposeT κ wide c
    let d ← recordT κ wide c
    let _ ← moveT κ (.record ⟨fun j => ((show (prims κ).sig.PK from c.keys.getD j.val []), (show (prims κ).kem.EK from c.linkKey (num j))), u,
      fun j => some (show (prims κ).sig.Sig from (c.links.getD j.val []).drop kemBytes), digestOf d⟩)
    modify fun s => { s with record := some c }
    pure (pure [])
  | .join i job => do
    let s ← get
    let some c := s.record | pure (throw .outOfTurn)
    let some j := Drawn.party p i | pure (throw .outOfTurn)
    if j ∈ p.C ∨ p.procs ≤ s.procs then return throw .outOfTurn
    let held := match job with
      | .keygen => (s.disk.find? (·.1 = i)).map fun k => (⟨k.2.2.1, k.2.2.2, k.2.1⟩ : Sharing)
      | .sign name .. => (s.disk.find? fun k => k.1 = i ∧ k.2.1 = name).map fun k => (⟨k.2.2.1, k.2.2.2, k.2.1⟩ : Sharing)
    let task := job.task c wide held
    let ok ← validT κ wide c
    let own : Prop := c.keys.getD (i - 1) [] = (show Bytes from (keys j).1) ∧ c.linkKey i = (show Bytes from (keys j).2)
    let fits : Prop := match job with | .keygen => held = none | .sign .. => held.isSome
    let rest : Prop := (task.sharing.isSome ↔ task.kind ≠ .keygen) ∧ (task.kind = .keygen → c.origin = zeros 64 ∧ c.parent = zeros 64) ∧
      (task.kind = .sign → 1 ≤ task.attempts ∧ task.attempts ≤ 64 ∧ 1 ≤ task.atOnce ∧ task.atOnce ≤ 8)
    if ¬ (ok ∧ rest ∧ i ∈ c.all ∧ own ∧ fits) then return throw .outOfTurn
    let _ ← c.all.mapM fun l => noteSig κ wide 9 (c.linkKey l)
    let name ← taskNameT κ wide task
    let o ← moveT κ (.start j (typedJob task))
    let some (v, e) := o.hello | pure (throw .outOfTurn)
    let hello := digestBytes v ++ (show Bytes from e)
    let _ ← noteSig κ wide 12 (name ++ byte i :: hello)
    let sg := sigBytes' κ (o.sigs j)
    modify fun s => { s with procs := s.procs + 1, shades := s.shades ++ [⟨s.procs, i, j, job, task, name, hello, 0, ⟨zeros 64, [], [], [], c.f, 0⟩, .hello, none, zeros 32, none⟩] }
    pure (pure (hello ++ sg))
  | .deliver n b => if 2 ^ 62 ≤ b.length then pure (throw .outOfTurn) else deliverT κ wide H E Ends n b
  | .approve n ctx m => do
    let s ← get
    if 2 ^ 62 ≤ ctx.length + m.length then return throw .outOfTurn
    let some x := s.shades[n]? | pure (throw .outOfTurn)
    let .sign name .. := x.job | pure (throw .outOfTurn)
    if (s.disk.find? fun k => k.1 = x.me ∧ k.2.1 = name).isNone then return throw .outOfTurn
    if ctx.length ≤ 255 then do
      let _ ← moveT κ (.approve n (formatted ctx m))
      let d ← dig κ wide 20 (formatted ctx m)
      setShade κ { x with approved := some d }
    else setShade κ { x with approved := none }
    pure (pure [])
  | .endorse i name m => do
    let s ← get
    let some j := Drawn.party p i | pure (throw .outOfTurn)
    if 2 ^ 62 ≤ m.length then return throw .outOfTurn
    let some k := s.disk.find? fun k => k.1 = i ∧ k.2.1 = name | pure (throw .outOfTurn)
    let _ ← noteSig κ wide 21 ((← s.record.elim (pure []) (recordT κ wide)) ++ (← keyNameT κ wide k.2.2.1 k.2.2.2) ++ m)
    let o ← moveT κ (.endorse j (digestOf name) m)
    pure (pure (sigBytes' κ (o.sigs j)))
/-- A move, with the digests signed in it kept apart from those of other moves. -/
def answerM (keys : Public p.N (prims κ)) (x : Party.Move) : Tr p κ x.Reply := do
  let old := (← get).twin
  modify fun s => { s with signed := [] }
  let r ← answerB κ wide H E Ends keys x
  modify fun s => { s with twin := s.twin || old }
  pure r
def Desk.empty : Desk p := ⟨[], none, [], [], [], 0, [], false, []⟩
/-- The run of the adversary on bytes. It gets the identity keys of the honest parties, as in the game on bytes. -/
def inner (𝒜 : Party.Adversary) (keys : Public p.N (prims κ)) : Prog (Calls p κ ⊕ Label × Input) (Inner p κ) ((Bytes × Bytes × Sig) × Desk p) :=
  (𝒜 ((upTo p.N).map fun i => if Honest p i then ((Drawn.party p i).map fun j => (show Bytes from (keys j).1)).getD [] else [])).serve
    (fun x s => answerM κ wide H E Ends keys x s) .empty
/-- The translator, with its private table drawn as it is read. -/
def translator (𝒜 : Party.Adversary) : Gyre.Keyed.Typed.Adversary p (prims κ) := fun keys =>
  (fun y : (Bytes × Bytes × Sig) × Desk p => (digestOf y.1.1, y.1.2)) <$>
    aside (V' := fun x : Label × Input => x.1.Out) (fun x => unif x.1.Out) (inner κ wide H E Ends 𝒜 keys)
end Gyre.Party.Bridge
