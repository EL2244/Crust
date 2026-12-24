import Gyre.Party.Statement.Wire
/-! # Gyre's party on bytes: a member of one batch

After the test of the dealings a member is an interpreter of its `Plan`. Each message of the coordinator moves the plan on by
one event, the view takes the event in, and the reply is what the next node asks for. -/
noncomputable section
namespace Gyre.Party
open Common Classical Finset
open Gyre.Engine (Ext Plan)

inductive Abort | malformed | outOfTurn | tooFew | notApproved
/-- A request for parts: the active members, and the numbers (from 1) of the wanted blocks. -/
structure Request where (active blocks : List ℕ)
def request (b : Bytes) (i : ℕ) (members : List ℕ) (f : ℕ) : Option Request := do
  let active ← parties b i members
  let blocks ← parties b (i + 1 + active.length) (upTo members.length)
  if 2 * f < active.length ∧ b.length = i + 2 + active.length + blocks.length then some ⟨active, blocks⟩ else none
/-- The group of block `b`: a cyclic window of `2f + 1` places of the active list, in rising order. -/
def Request.group (r : Request) (f b : ℕ) : List ℕ :=
  let n := r.active.length
  ((List.range n).filter fun k => (k + n - (b - 1) % n) % n ≤ 2 * f).map (r.active.getD · 0)

inductive Vote | none | cast | disclosed
/-- A member after the test: the dealers, the keys that it got from them, its view and its place in the program. `shown`
counts the openings after the lock, of key generation or of the current set of attempts. -/
structure Run where (members : List ℕ) (got : List Bytes) (view : Bytes) (plan : Plan Fq) (locked : Bool) (shown : ℕ) (vote : Vote)
inductive Phase
  | hello (seed : Bytes)
  /-- A member that the coordinator replays holds the dealers' keys already. -/
  | dealt (header : Bytes) (own : List Fq) (got : List Bytes)
  | objected (own : List Fq) (got : List Bytes) (missing : List ℕ) (failed : Bool) (test : Bytes)
  | running (r : Run)
/-- `stored` holds a new share with the reply that certifies it, and `last` tells whether the current message ends its delivery.
`log` lists the views at which shares left after the lock, but for the gift of a resharing, each with the count of attempts that began there. No step reads it. -/
structure Member where
  (task : Task) (me : ℕ) (link spareSeed hedge hello : Bytes) (s1 : Vec 5 Fq) (seen calls : ℕ) (seed : Bytes) (batch : Batch) (phase : Phase)
  (stated earlier approved : Option Bytes) (stored : Option (Share × Bytes)) (last : Bool) (log : List (Bytes × ℕ))
abbrev Reply := Except Abort (Bytes × Member)
variable (O : Oracles) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)

/-- The share of newcomer `j` in a sharing of degree `f`. -/
def gift (f : ℕ) (s1 : Vec 5 Fq) (τ : ℕ → Fq) (j : ℕ) : List Fq :=
  List.ofFn fun i : Fin (5 * 256) => s1 i + ∑ k ∈ range f, (j : Fq) ^ (k + 1) * τ (1280 * k + i)
/-- The program of a task on `n` extracted values. -/
def Task.program (x : Task) (n : ℕ) (s1 : Vec 5 Fq) (τ : ℕ → Fq) : Plan Fq :=
  match x.kind, x.sharing, x.target with
  | .keygen, _, _ => Engine.keygen E τ
  | .sign, some s, _ => Engine.sign x.suite H (s.rho, E s.rho) s.t s1 (x.atOnce - 1) (x.fit n) τ
  | .reshare, _, some c => .echo (.lock (.echo (.tell (c.all.flatMap (gift c.f s1 τ)) .stop)))
  | _, _, _ => .stop
/-- The first view reads the dealers and their headers with no signature, and `t` with the transform of `A`. -/
def Task.firstView (x : Task) (B : Batch) (d : ℕ) (test : Bytes) : Bytes :=
  O.view B.sid 2 (test.take (1 + d) ++ heads test (1 + d) d B.headerLen (B.headerLen + sigBytes) ++ x.sharing.elim [] fun s =>
    O.digest 8 (pack (List.ofFn s.t ++ (List.ofFn fun r => (List.ofFn fun c =>
      (Fips204.ntt (.ofFn (E s.rho r c))).toList).flatten).flatten)))

namespace Member
variable (x : Member)
def made (l : ℕ) : Bytes := O.dealtKey x.seed x.batch.sid x.me l
def at' (r : Run) : Member := { x with phase := .running r }
/-- What a tag covers: its kind, the batch, the view and the digest of a body. A vote covers no view. -/
def statement (r : Run) (kind : ℕ) (body : Bytes) : Bytes :=
  O.digest 17 (byte kind :: x.batch.sid ++ (if kind = 7 then zeros 64 else r.view) ++ body)
/-- One tag for each other member, under the key that it dealt. The member remembers its last two statements. -/
def vouch (r : Run) (kind : ℕ) (body : Bytes) : Bytes × Member :=
  let y := x.statement O r kind body
  (((r.members.zip r.got).filter (·.1 ≠ x.me)).flatMap fun (l, k) => O.tag (O.tagKey k x.batch.sid l x.me) x.batch.sid x.me l y,
    { x.at' r with stated := some y, earlier := x.stated })
def echo (r : Run) (kind : ℕ) : Bytes × Member := let y := x.vouch O r kind (zeros 64); (4 :: y.1, y.2)
/-- The senders of the tags or signatures that fill the bytes from place `i`, each with its proof. -/
def proofs (r : Run) (b : Bytes) (i : ℕ) : Option (List (ℕ × Bytes)) := do
  let l ← parties b i r.members
  let size ← [32, sigBytes].find? fun size => b.length = i + 1 + (1 + size) * l.length
  some (l.mapIdx fun k j => (j, cut b (i + 1 + l.length + size * k) size))
/-- The proof is a tag under the key that this member dealt to `j`, or a signature of `j`. -/
def Vouched (j : ℕ) (proof y : Bytes) : Prop := j ≠ x.me ∧
  if proof.length = 32 then proof = O.tag (O.tagKey (x.made O j) x.batch.sid x.me j) x.batch.sid j x.me y
  else x.task.who.signed O j "gyre/statement" y proof
/-- `T` members, this one among them, vouch for the statement with no body. -/
def Quorum (r : Run) (kind : ℕ) (b : Bytes) : Prop := ∃ l ∈ proofs r b 0,
  x.task.who.T ≤ 1 + l.countP fun a => decide (x.Vouched O a.1 a.2 (x.statement O r kind (zeros 64)))
/-- A robust opening: `f` other vectors and the member's own fix the polynomials, and `2f + 1` members vouch for their points. -/
def opened (r : Run) (kind : ℕ) (own : List Fq) (b : Bytes) : Option (List Fq) := do
  let f := x.task.who.f; let n := own.length
  let base ← parties b 0 r.members
  if base.length ≠ f ∨ x.me ∈ base then none
  let l ← proofs r b (1 + f + f * packedLen n)
  let v ← (List.range f).mapM fun k => unpack b (1 + f + k * packedLen n) n
  let point (j : ℕ) := through (base ++ [x.me]) (v ++ [own]) j n
  if 2 * f + 1 ≤ 1 + l.countP fun a => decide (x.Vouched O a.1 a.2 (x.statement O r kind (O.digest 19 (pack (point a.1)))))
  then some (point 0) else none
/-- The parts of the wanted blocks in whose groups the member stands: the weighted local value, and a pad for each other member
of the group. Pads read the view and the group. -/
def parts (r : Run) (v : List Fq) (req : Request) : Bytes :=
  2 :: pack (req.blocks.flatMap fun b =>
    let G := req.group x.batch.f b
    let start := (b - 1) * v.length / r.members.length
    let pad (l c : ℕ) := O.pads (xor (O.padHalf (x.made O l) x.batch.sid x.me l)
      (O.padHalf (r.got.getD (r.members.idxOf l) []) x.batch.sid l x.me)) x.batch.sid (min x.me l) (max x.me l)
      (O.digest 18 (r.view ++ putParties G)) b c
    if x.me ∈ G then (List.range (b * v.length / r.members.length - start)).map fun c =>
      weight G 0 x.me * v.getD (start + c) 0 + ((G.erase x.me).map fun l => if x.me < l then pad l c else -pad l c).sum
    else [])
/-- Parts are computed for the last message of a delivery alone. -/
def answerParts (r : Run) (v : List Fq) (req : Request) : Bytes := if x.last then x.parts O r v req else [2]
/-- The shares `v` of all newcomers, each under a pad of its link, with the digests of all parcels under one signature. -/
def give (me : Identity) (r : Run) (v : List Fq) : Bytes :=
  let parcels := x.task.target.elim [] fun c => c.all.map fun j => (linkTo O x.link (c.linkKey j)).elim [] fun (ct, secret) =>
    ct ++ pack ((List.range 1280).map fun i => O.givePad secret x.batch.sid x.me j r.view ct i + v.getD (1280 * (j - 1) + i) 0)
  let digests := parcels.flatMap (O.digest 23)
  8 :: digests ++ me.sign O "gyre/given" (O.digest 22 (x.task.name O ++ x.batch.sid ++ r.view ++ digests)) ++ parcels.flatten
/-- The kind of the tags of an echo, and of the opening with the number `shown`. -/
def echoKind (r : Run) : ℕ := if r.locked then 3 else 1
def showKind (r : Run) : ℕ := if r.locked then 3 + r.shown else 2

/-- Enters a node of the program and replies. A challenge and the lock take no message. -/
def enter (me : Option Identity) (req : Request) (r : Run) : Plan Fq → Bytes × Member
  | .coin k => let γ := O.challenge r.view
    enter me req { r with view := O.view r.view 14 (pack (List.ofFn γ)) } (k γ)
  | .lock k => enter me req { r with locked := true } k
  | .sum v k => (x.answerParts O r v req, x.at' { r with plan := .sum v k })
  | .echo k => x.echo O { r with plan := .echo k } (echoKind r)
  | .show v note k =>
    let r := { r with plan := .show v note k, shown := if ¬ r.locked then 0 else if note = [] then r.shown + 1 else 1 }
    let y := x.vouch O r (showKind r) (O.digest 19 (pack v))
    (5 :: pack v ++ y.1, { y.2 with log := if r.locked then (r.view, note.length) :: x.log else x.log })
  | .tell v k => if x.task.kind = .reshare then (me.elim [] (x.give O · r v), x.at' { r with plan := k })
    else (10 :: pack v, { x.at' { r with plan := k, view := O.view r.view 15 [] } with log := (r.view, 0) :: x.log })
  | .ask k => ([7], x.at' { r with plan := .ask k })
  | .store rho t s1 => let s := Party.made O x.batch.sid r.view rho t
    let reply := 7 :: me.elim [] (·.sign O "gyre/certificate" (O.digest 6 (x.task.name O ++ (PK.of (rho, E rho) t).encode ++ s.name)))
    ([7], { x.at' { r with plan := .stop } with
      stored := if Ends rho then some (⟨s, x.task.who.name O, x.me, x.task.wide, s1, x.link⟩, reply) else x.stored })
  | .stop => ([if r.locked then 7 else 3], x.at' { r with plan := .stop })

/-- Step 1: the list must hold the member's own hello. -/
def start (me : Option Identity) (seed b : Bytes) : Reply := do
  let some id := me | throw .outOfTurn
  let some B := batchOf O x.task b | throw .malformed
  if x.me ∉ B.listed ∨ cut b (1 + B.listed.length + B.listed.idxOf x.me * (helloHead + sigBytes)) helloHead ≠ x.hello.take helloHead then
    throw .malformed
  let seed := O.sessionSeed seed B.sid x.me
  let d := B.deal O x.me seed (B.seals O x.task.who x.me seed x.link)
  pure (1 :: d.header ++ id.sign O "gyre/header" (B.named O 14 x.me d.header) ++ d.parcels.flatten,
    { x with batch := B, seed, phase := .dealt d.header d.own [] })
/-- The signed header and the member's parcel of dealer number `k` in a test with the dealers `D`, and the place after all parcels. -/
def signedHeader (D : List ℕ) (b : Bytes) (k : ℕ) : Bytes :=
  cut b (1 + D.length + k * (x.batch.headerLen + sigBytes)) (x.batch.headerLen + sigBytes)
def parcelAt (D : List ℕ) (k : ℕ) : ℕ :=
  1 + D.length * (1 + x.batch.headerLen + sigBytes) + ((D.take k).map (x.batch.parcelLen · x.me)).sum
def parcel (D : List ℕ) (b : Bytes) (k : ℕ) : Bytes := cut b (x.parcelAt D k) (x.batch.parcelLen (D.getD k 0) x.me)
/-- The dealers and the request of a test whose lengths, digests and signatures hold. -/
def wellFormed (header b : Bytes) : Option (List ℕ × Request) := do
  let D ← parties b 0 x.batch.listed
  let req ← request b (x.parcelAt D D.length) D x.batch.f
  if x.task.who.T ≤ D.length ∧ x.me ∈ D ∧ (x.task.kind = .sign → x.task.fit ((x.batch.len - 16) * (D.length - x.batch.f)) ≠ 0) ∧
    ∀ k < D.length, let i := D.getD k 0; let h := (x.signedHeader D b k).take x.batch.headerLen
      (if i = x.me then h = header else x.batch.Fits O i x.me h (x.parcel D b k)) ∧
      x.task.who.signed O i "gyre/header" (x.batch.named O 14 i h) ((x.signedHeader D b k).drop x.batch.headerLen)
  then some (D, req) else none
/-- With the keys `got`, the member tests its points, and begins its program or complains. It complains also if a key has failed
under its spare key. -/
def begin (me : Option Identity) (own : List Fq) (got : List Bytes) (failed : Bool) (D : List ℕ) (b : Bytes) (req : Request) : Bytes × Member :=
  let points := (List.range D.length).mapM fun k => if D.getD k 0 = x.me then some own else
    x.batch.receive O (D.getD k 0) x.me ((x.signedHeader D b k).take x.batch.headerLen) (x.parcel D b k) (got.getD k [])
  x.enter O E Ends me req ⟨D, got, x.task.firstView O E x.batch D.length b, .stop, false, 0, .none⟩ <|
    points.elim .stop fun v => if failed then .stop else x.task.program H E ((x.batch.len - 16) * (D.length - x.batch.f)) x.s1 (tape D v x.batch.f)
/-- Step 2. A key that fails on a link gives an objection. -/
def test (me : Option Identity) (header : Bytes) (own : List Fq) (got : List Bytes) (b : Bytes) : Reply := do
  let some (D, req) := x.wellFormed O header b | throw .malformed
  if got.length = D.length then return x.begin O H E Ends me own got false D b req
  let some id := me | throw .outOfTurn
  let spare (i : ℕ) : Prop := (x.me, i) ∈ x.batch.objections
  let keys := D.mapIdx fun k i => if i = x.me then some (zeros 32) else
    x.batch.unseal O (spare i) i x.me (if spare i then x.spareSeed else O.linkKemSeed x.link) ((x.parcel D b k).take sealBytes)
      (cut (x.parcel D b k) sealBytes 64)
  let missing := ((D.zip keys).filter fun a => a.2 = none ∧ ¬ spare a.1).map (·.1)
  let failed : Bool := ∃ a ∈ D.zip keys, a.2 = none ∧ spare a.1
  let got := keys.map (·.getD (zeros 32))
  if missing = [] then return x.begin O H E Ends me own got failed D b req
  pure (11 :: missing.flatMap fun i => byte x.me :: byte i :: id.sign O "gyre/objection" (objectionText O x.task.who x.me i),
    { x with phase := .objected own got missing failed b })
/-- Each valid objection against this member gets a fresh encapsulation of the same key. -/
def answer (b : Bytes) : Reply := do
  let some l := objections O x.task.who x.batch.listed b 0 | throw .malformed
  pure (12 :: (l.filter (·.2 = x.me)).flatMap fun a => x.batch.fresh O x.seed x.me a.1, x)
/-- The answers to the member's objections, and a request. -/
def answered (me : Option Identity) (own : List Fq) (got : List Bytes) (missing : List ℕ) (failed : Bool) (test b : Bytes) :
    Reply := do
  let some l := parties b 0 x.batch.listed | throw .malformed
  let some D := parties test 0 x.batch.listed | throw .malformed
  let some req := request b (1 + l.length * (1 + sealBytes)) D x.batch.f | throw .malformed
  if l ≠ missing then throw .malformed
  let key (i : ℕ) := x.batch.unseal O true i x.me x.spareSeed (cut b (1 + l.length + l.idxOf i * sealBytes) sealBytes)
    (cut (x.parcel D test (D.idxOf i)) sealBytes 64)
  let got := got.mapIdx fun k old => if D.getD k 0 ∈ l then (key (D.getD k 0)).getD old else old
  pure (x.begin O H E Ends me own got (failed ∨ ∃ i ∈ l, key i = none) D test req)
/-- The bytes have the form of a message with a context string. -/
def IsRequest (m : Bytes) : Prop := 2 ≤ m.length ∧ m.getD 0 0 = 0 ∧ (m.getD 1 0).val ≤ m.length - 2
/-- The place at which the message starts, if `T` parties have signed their approval of it before that place. -/
def approvals (b : Bytes) : Option ℕ := do
  let s ← x.task.sharing
  let l ← parties b 0 x.task.who.all
  let stop := 1 + l.length * (1 + sigBytes)
  if l.length = x.task.who.T ∧ stop < b.length ∧ IsRequest (b.drop stop) ∧
    x.task.who.allSigned O l "gyre/approval" (O.digest 21 (x.task.who.name O ++ keyName O s.rho s.t ++ b.drop stop)) b (1 + l.length) then some stop else none

/-- A message to a member that has passed its test and not voted. After the lock each step needs the identity. -/
def run (me : Option Identity) (r : Run) (kind : ℕ) (b : Bytes) : Reply :=
  let next (mark : ℕ) (taken : Bytes) (req : Request) (y : Member) (c : Plan Fq) : Reply :=
    pure (y.enter O E Ends me req { r with view := O.view r.view mark taken } c)
  let asked (i : ℕ) : Except Abort Request := (request b i r.members x.batch.f).elim (throw .malformed) pure
  if r.locked ∧ me = none then throw .outOfTurn else
  match kind, r.locked, r.plan with
  | 11, false, _ => x.answer O b
  | 12, false, c => do
    let some l := parties b 0 x.batch.listed | throw .malformed
    match c with
    | .sum v _ => pure (x.answerParts O r v (← asked (1 + l.length * (1 + sealBytes))), x)
    | .echo _ => pure (x.echo O r 1)
    | .show .. => throw .outOfTurn
    | _ => pure ([3], x)
  | 3, false, .sum v k => do
    let some o := unpack b 0 v.length | throw .malformed
    next 3 (pack o) (← asked (packedLen v.length)) x (k o)
  | 4, false, .sum v _ => do pure (x.answerParts O r v (← asked 0), x)
  | 5, _, .echo k => if x.Quorum O r (echoKind r) b then next 5 [] ⟨[], []⟩ x k else throw .tooFew
  | 6, _, .show v _ k => (x.opened O r (showKind r) v b).elim (throw .tooFew) fun o => next 6 (pack o) ⟨[], []⟩ x (k o)
  | 7, true, .ask k => if x.approved = some (O.digest 20 b) then next 7 b ⟨[], []⟩ { x with approved := none } (k b) else throw .notApproved
  | 10, true, .ask k => (x.approvals O b).elim (throw .notApproved) fun i =>
      next 7 (b.drop i) ⟨[], []⟩ x (k (b.drop i))
  | 8, false, _ => pure (x.echo O { r with vote := .cast } 7)
  | _, _, _ => throw .outOfTurn
/-- One message, by its first byte and its body. -/
def handle (me : Option Identity) (kind : ℕ) (b : Bytes) : Reply :=
  match kind, x.phase with
  | 1, .hello seed => x.start O me seed b
  | 2, .dealt header own got => x.test O H E Ends me header own got b
  | 11, .objected .. => x.answer O b
  | 12, .objected own got missing failed test => x.answered O H E Ends me own got missing failed test b
  | _, .running r => match r.vote with
    | .none => x.run O E Ends me r kind b
    | .cast => if kind ≠ 9 then throw .outOfTurn else
        if x.Quorum O r 7 b then pure (6 :: x.seed, x.at' { r with vote := .disclosed }) else throw .tooFew
    | .disclosed => throw .outOfTurn
  | _, _ => throw .outOfTurn
/-- A signature on one of the last two statements that the member has tagged. -/
def attest (me : Option Identity) (b : Bytes) : Except Abort Bytes := do
  let some id := me | throw .outOfTurn
  if b.length ≠ 65 ∨ b.head? ≠ some 13 then throw .malformed
  if x.stated ≠ some b.tail ∧ x.earlier ≠ some b.tail then throw .outOfTurn
  pure (14 :: id.sign O "gyre/statement" b.tail)
/-- The frames of a delivery, each a number, a length and a message. Old messages are skipped, and an abort ends the delivery. -/
def frames (me : Option Identity) : ℕ → Member → Except Abort Bytes → Bytes → Except Abort Bytes × Member
  | n + 1, x, last, b@(_ :: _) =>
    let num := number (b.take 4); let len := number (cut b 4 4); let m := cut b 8 len
    if b.length < 9 ∨ len = 0 ∨ b.length < 8 + len then (throw .malformed, x)
    else if num = 2 ^ 32 - 1 then (x.attest O me m, x)
    else if x.seen < num ∨ num = 2 ^ 32 - 2 then (throw .malformed, x)
    else if num < x.seen then frames me n x last (b.drop (8 + len))
    else let x := { x with last := b.length = 8 + len }; match x.handle O H E Ends me (m.headD 0).val m.tail with
      | .ok (reply, y) => frames me n { y with seen := y.seen + 1 } (pure reply) (b.drop (8 + len))
      | .error e => (throw e, x)
  | _, x, last, _ => (last, x)
/-- A delivery. An empty one gets the count of messages taken, and so does a lack of tags or of approval, under another first
byte. Frames before one that aborts keep their effect. Each call hedges its signatures afresh. -/
def step (me : Option Identity) (b : Bytes) : Except Abort Bytes × Member :=
  let x := { x with calls := (x.calls + 1) % 2 ^ 64 }
  let me := me.map fun id => { id with fresh := O.hedge x.hedge x.calls }
  match frames O H E Ends me b.length x (if b = [] then pure (9 :: word x.seen) else throw .outOfTurn) b with
  | (.error .tooFew, y) | (.error .notApproved, y) => (pure (13 :: word y.seen), y)
  | y => y
/-- The caller approves the next message, formatted as in FIPS 204. -/
def approve (context message : Bytes) : Member :=
  { x with approved := if context.length ≤ 255 then some (O.digest 20 (0 :: byte context.length :: context ++ message)) else none }
/-- The new share and its certificate leave once, and only if the caller holds no share under the link seed. -/
def takeShare (held : Option Share) : Option (Share × Bytes) × Member := (if held.isSome then none else x.stored, { x with stored := none })
end Member

/-- A party joins one batch of a task, with its link seed, its share and fresh bytes, and gives its hello. -/
def join (me : Identity) (task : Task) (i : ℕ) (link : Bytes) (share : Option Share) (fresh : Bytes) : Option (Member × Bytes) :=
  let head := O.nonce link fresh (task.name O) ++ O.kemKey (O.spareSeed link fresh (task.name O))
  let hedge := O.hedgeSeed link fresh (task.name O)
  let hello := head ++ { me with fresh := O.hedge hedge 0 }.sign O "gyre/hello" (helloText O (task.name O) i head)
  if task.Valid O ∧ i ∈ task.who.all ∧ task.who.keys.getD (i - 1) [] = me.vk ∧ O.kemKey (O.linkKemSeed link) = task.who.linkKey i ∧
    match task.sharing with
    | none => share = none
    | some s => ∃ h ∈ share, h.sharing = s ∧ h.committee = task.who.name O ∧ h.party = i ∧ h.wide = task.wide
  then some (⟨task, i, link, O.spareSeed link fresh (task.name O), hedge, hello, (task.sharing.bind fun _ => share).elim 0 (·.s1), 0, 0, zeros 32,
    ⟨zeros 64, [], [], [], task.who.f, 0⟩, .hello (O.batchSeed link fresh (task.name O)), none, none, none, none, true, []⟩, hello)
  else none
end Gyre.Party
