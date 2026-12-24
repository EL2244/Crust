import Gyre.Party.Statement.Newcomer
/-! # An honest coordinator on bytes

Safety does not rest on the coordinator. It follows the program of the batch on zero shares, which shows the size and kind of
each round, adds parts, relays tags, decodes shares and names parties that lie. `dec` is any decoder that meets `Decodes`, and
`assemble` forms a signature from the public key, `c~`, `z` and `w₁`. -/
noncomputable section
namespace Gyre.Party
open Common Classical Finset
open Gyre.Engine (Ext Plan gatesOf)
open Gyre.Circuit (Circ)

/-- By number less one: the parties that lied, those that fell silent and those that say that they have erased the sharing, and the
valid objections as they were sent. -/
structure Book where (lied silent gone : List Bool) (objections : List Bytes)
/-- A book for `n` parties, as `Book::new` and earlier batches leave it: the objections have their length, and rise. -/
def Book.Fits (b : Book) (n : ℕ) : Prop := b.lied.length = n ∧ b.silent.length = n ∧ b.gone.length = n ∧ (∀ r ∈ b.objections, r.length = 2 + sigBytes) ∧
  b.objections.Pairwise fun x y => x.take 2 < y.take 2
/-- The book holds the objection `y`, perhaps from a batch that runs beside this one. -/
def Book.Holds (b : Book) (y : ℕ × ℕ) : Prop := ∃ r ∈ b.objections, ((r.getD 0 0).val, (r.getD 1 0).val) = y
/-- Takes in what another batch under the same record has noted. An objection that both books hold counts once, and each party
that has then made more than `f` objections is named. The caller gives the committee's `f`, and a smaller one can name an honest party. -/
def Book.merge (b c : Book) (f : ℕ) : Book :=
  let all := b.objections.merge (c.objections.filter fun r => r.take 2 ∉ b.objections.map (·.take 2)) fun x y => ¬ y.take 2 < x.take 2
  ⟨(List.zipWith (· || ·) b.lied c.lied).mapIdx fun k v => v || f < all.countP fun r => (r.getD 0 0).val = k + 1,
    List.zipWith (· || ·) b.silent c.silent, List.zipWith (· || ·) b.gone c.gone, all⟩
inductive Event
  | next | ready | declined | signature (σ : Bytes) (tried : ℕ) | exhausted (tried : ℕ) | key (s : Sharing) (parties : List ℕ) (receipts : List Bytes)
  | gifts | failed
/-- One message: a common part, a part for each member, and the digests of the replies by place in the list. -/
structure Entry where (common : Bytes) (own : List Bytes) (replies : List (Option Bytes))
inductive Mode | dealing | answers | running | votes | seeds | over
inductive Side | none | attest | again
abbrev Answers := List (ℕ × Bytes)
/-- By place in the list, `seen` and `sent` count the messages that a party has taken and was sent, and `behind` marks one that
stopped at an old message, may have taken a struck request, or says that it has erased the sharing. `set` holds the public part of each attempt of the current
set with its high bits, and `vouched` the message that passed on
tags last: its number, the senders with their statements, and the place of the tags. `idle` is the view and the node before the last
request to sign. -/
structure Lead where
  (task : Task) (book : Book) (batch : Batch) (members : List ℕ) (headers seals : List Bytes) (objections : List (ℕ × ℕ))
  (log : List Entry) (seen sent : List ℕ) (away behind : List Bool) (view : Bytes) (side : Side) (lacking : List ℕ) (held : Answers)
  (vouched : ℕ × Answers × ℕ) (mode : Mode) (plan : Plan Fq) (locked : Bool) (shown : ℕ) (sums : List Fq) (request : Request)
  (set : List (Circ Fq (Option Sig) × Vec 6 (ZMod 16))) (tried : ℕ) (gifts : Answers) (idle : Bytes × Plan Fq)
variable (O : Oracles) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
  (dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))) (assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes)
def Request.bytes (r : Request) : Bytes := putParties r.active ++ putParties r.blocks
/-- A member as the coordinator replays it, from a disclosed seed, its dealing and the keys toward it. -/
def replayed (x : Task) (i : ℕ) (B : Batch) (seed : Bytes) (d : Dealing) (got : List Bytes) : Member :=
  ⟨x, i, zeros 64, zeros 64, zeros 64, [], 0, 1, 0, seed, B, .dealt d.header d.own got, none, none, none, none, true, []⟩

namespace Lead
variable (c : Lead)
def place (i : ℕ) : ℕ := c.batch.listed.idxOf i
def send (common : Bytes) (own : List Bytes) (mode : Mode) : Event × Lead :=
  (.next, { c with log := c.log ++ [⟨common, own, c.batch.listed.map fun _ => none⟩], mode })
def fail : Event × Lead := (.failed, { c with mode := .over })
def vote : Event × Lead := { c with vouched := (0, c.vouched.2) }.send [8] [] .votes
def name (l : List ℕ) : Lead := { c with book := { c.book with lied := l.foldl (fun b i => b.set (i - 1) true) c.book.lied } }
def hush (i : ℕ) (v : Bool) : Lead := { c with book := { c.book with silent := c.book.silent.set (i - 1) v } }
def leave (i : ℕ) : Lead := { c with book := { c.book with gone := c.book.gone.set (i - 1) true } }
/-- A bare end outside key generation says that the party has erased the sharing. -/
def Ended (b : Bytes) : Prop := b = [7] ∧ c.task.kind ≠ .keygen
/-- A false answer is a lie, and a missing one is silence, unless the party is gone. -/
def missed (a : Answers) (i : ℕ) : Lead :=
  if i ∈ a.map (·.1) then c.name [i] else if c.book.gone.getD (i - 1) false then c else c.hush i true
/-- Message number `k` as member `i` gets it. -/
def frame (k i : ℕ) : Bytes := (c.log[k]?).elim [] fun e =>
  let m := e.common ++ e.own.getD (c.members.idxOf i) []
  word k ++ word m.length ++ m
/-- The parties that get a delivery in the next round. -/
def served : List ℕ := if c.side matches .attest then c.vouched.2.1.map (·.1) else c.members.filter fun i =>
  (c.side matches .none ∨ i ∈ c.lacking) ∧ ¬ c.book.lied.getD (i - 1) false ∧ ¬ c.behind.getD (c.place i) false
/-- The deliveries of the next round: all messages that a member has not taken, or nothing for one that was silent. -/
def outgoing : Answers :=
  if c.side matches .attest then c.vouched.2.1.map fun (i, y) => (i, [255, 255, 255, 255, 65, 0, 0, 0, 13] ++ y)
  else c.served.map fun i => let seen := c.seen.getD (c.place i) 0
    (i, if c.away.getD (c.place i) false then [] else (List.range' seen (c.log.length - seen)).flatMap (c.frame · i))
/-- The members that are neither named nor away, and have taken all messages. -/
def present : List ℕ := c.members.filter fun i =>
  ¬ c.book.lied.getD (i - 1) false ∧ ¬ c.away.getD (c.place i) false ∧ c.log.length ≤ c.seen.getD (c.place i) 0
/-- Those among them that have never been silent. -/
def steady : List ℕ := c.present.filter fun i => ¬ c.book.silent.getD (i - 1) false
/-- A new round for the node `P`, with all blocks wanted. -/
def round (P : Plan Fq) : Lead :=
  { c with plan := P, sums := (match P with | .sum v _ => v.map fun _ => 0 | _ => []), request := ⟨c.steady, upTo c.members.length⟩ }

/-- A count of messages taken, from a member that comes back. A count out of range is a lie. -/
def back (i : ℕ) (b : Bytes) : Lead :=
  if b.length = 5 ∧ (b.head? = some 9 ∨ b.head? = some 13) then
    if number b.tail < c.seen.getD (c.place i) 0 ∨ c.sent.getD (c.place i) 0 < number b.tail then c.name [i]
    else { c with seen := c.seen.set (c.place i) (number b.tail), away := c.away.set (c.place i) false }
  else c
/-- Notes silence, returns and lacks, and keeps the answers to the last message. -/
def sort (replies : List (ℕ × Option Bytes)) : Answers × Lead :=
  replies.foldl (fun (a, c) (i, r) =>
    let b := r.getD []; let k := c.place i; let last := c.log.length - 1
    let c := if c.away.getD k false then c else { c with sent := c.sent.set k (last + 1) }
    if b = [] then (a, { c.hush i true with away := c.away.set k true })
    else if c.Ended b then (a, { c.leave i with behind := c.behind.set k true })
    else if c.away.getD k false then (a, c.back i b)
    else if b.length = 5 ∧ b.head? = some 13 then
      let c := c.back i b; let seen := c.seen.getD k 0
      if ¬ ∃ e ∈ c.log[seen]?, e.common.head? ∈ [some 5, some 6, some 9, some 7, some 10] then (a, c.name [i])
      else if seen = last then (a, { c with lacking := c.lacking ++ [i] }) else (a, { c with behind := c.behind.set k true })
    else
      let log := if last = 0 then c.log else c.log.modify last fun e => { e with replies := e.replies.set k (some (O.digest 24 b)) }
      (a ++ [(i, b)], { c with seen := c.seen.set k (last + 1), log })) ([], { c with lacking := [] })
/-- Signatures take the place of the tags for the members that lack them, if `T` hold. -/
def attested (replies : List (ℕ × Option Bytes)) : Event × Lead :=
  let good (x : (ℕ × Bytes) × ℕ × Option Bytes) : Prop := ∃ b ∈ x.2.2, b.length = 1 + sigBytes ∧ b.head? = some 14 ∧
    c.task.who.signed O x.1.1 "gyre/statement" x.1.2 b.tail
  let l := c.vouched.2.1.zip replies
  let c := l.foldl (fun c x => if good x then c else if ∃ b ∈ x.2.2, c.Ended b then c.leave x.1.1 else if x.2.2.isSome then c.name [x.1.1] else c.hush x.1.1 true) c
  let g := l.filter good
  if g.length < c.task.who.T then c.fail else
  let mend (k : ℕ) (b : Bytes) := if c.members.getD k 0 ∈ c.lacking then
    b.take c.vouched.2.2 ++ putParties (g.map (·.1.1)) ++ g.flatMap fun x => (x.2.2.getD []).tail else b
  (.next, { c with side := .again, log := c.log.modify c.vouched.1 fun e => { e with own := e.own.mapIdx mend } })

/-- The place of the parcel for the listed party number `k` in a dealing of `i`. -/
def parcelAt (i k : ℕ) : ℕ := 1 + c.batch.headerLen + sigBytes + ((c.batch.listed.take k).map (c.batch.parcelLen i)).sum
def parcel (i : ℕ) (b : Bytes) (l : ℕ) : Bytes := cut b (c.parcelAt i (c.place l)) (c.batch.parcelLen i l)
def Dealt (i : ℕ) (b : Bytes) : Prop := let h := cut b 1 c.batch.headerLen
  b.head? = some 1 ∧ b.length = c.parcelAt i c.batch.listed.length ∧
  c.task.who.signed O i "gyre/header" (c.batch.named O 14 i h) (cut b (1 + c.batch.headerLen) sigBytes) ∧
  ∀ l ∈ c.batch.listed, l ≠ i → c.batch.Fits O i l h (c.parcel i b l)
/-- Keeps every dealer whose dealing has its form, and sends the test. -/
def dealt (a : Answers) : Event × Lead :=
  let g : Answers := a.filter fun x => c.Dealt O x.1 x.2
  let c : Lead := c.name ((a.filter fun x => ¬ c.Dealt O x.1 x.2).map (·.1))
  let n := (c.batch.len - 16) * (g.length - c.batch.f)
  if g.length < c.task.who.T ∨ (c.task.kind = .sign ∧ c.task.fit n = 0) then c.fail else
  let body := putParties (g.map (·.1)) ++ g.flatMap fun x => cut x.2 1 (c.batch.headerLen + sigBytes)
  let seals := g.map fun x => c.batch.listed.flatMap fun l => if l = x.1 then zeros sealBytes else (c.parcel x.1 x.2 l).take sealBytes
  let view := c.task.firstView O E c.batch g.length body
  let members := g.map (·.1); let headers := g.map (cut ·.2 1 c.batch.headerLen)
  let c : Lead := round { c with members, headers, seals, view } (c.task.program H E n 0 0)
  if c.request.active.length ≤ 2 * c.batch.f then c.fail else
  c.send (2 :: body) (g.map fun l => (g.flatMap fun x => c.parcel x.1 x.2 l.1) ++ c.request.bytes) .running
/-- Takes the objections among the answers to the test, and names a party whose objections fail or pass `f` in all. -/
def object (a : Answers) : Lead :=
  if c.log.length ≠ 2 then c else (a.filter (·.2.head? = some 11)).foldl (fun c (i, b) =>
    match Party.objections O c.task.who c.members b 1 with
    | some l => if l ≠ [] ∧ (∀ y ∈ l, y.1 = i ∧ y ∉ c.batch.objections) ∧
          c.book.objections.countP (·.head? = some (byte i)) + (l.filter (¬ c.book.Holds ·)).length ≤ c.batch.f then
        let filed := ((List.range l.length).filter fun k => ¬ c.book.Holds (l.getD k (0, 0))).foldl (fun s k => s.orderedInsert (fun x y : Bytes => x.take 2 < y.take 2)
          (cut b (1 + k * (2 + sigBytes)) (2 + sigBytes))) c.book.objections
        let log := c.log.modify 1 fun e => { e with replies := e.replies.set (c.place i) none }
        { c with objections := c.objections ++ l, log, book := { c.book with objections := filed } }
      else c.name [i]
    | none => c.name [i]) c
def Objected : Prop := c.log.length = 2 ∧ c.objections ≠ []
def askAnswers : Event × Lead :=
  c.send (11 :: (c.book.objections.filter fun r => ((r.getD 0 0).val, (r.getD 1 0).val) ∈ c.objections).flatten) [] .answers
/-- Passes on the answers to objections. A dealer that gives none is noted, and the batch ends. -/
def answered (a : Answers) : Event × Lead :=
  let against (i : ℕ) := c.objections.filter (·.2 = i)
  let sealed (y : ℕ × ℕ) := (a.find? fun x => x.1 = y.2 ∧ x.2.head? = some 12 ∧ x.2.length = 1 + (against y.2).length * sealBytes).map
    fun x => cut x.2 (1 + (against y.2).idxOf y * sealBytes) sealBytes
  let c : Lead := c.objections.foldl (fun c y => if (sealed y).isSome then c else c.missed a y.2) c
  let c : Lead := { c with request := { c.request with active := c.steady } }
  if (∃ y ∈ c.objections, sealed y = none) ∨ c.present.length < c.task.who.T ∨ c.steady.length ≤ 2 * c.batch.f then c.fail else
  c.send [12] (c.members.map fun l => let mine := c.objections.filter (·.1 = l)
    putParties (mine.map (·.2)) ++ mine.flatMap (fun y => (sealed y).getD []) ++ c.request.bytes) .running
/-- Sends the sums of a round with the request for the next. A last challenge of zero leads to votes. -/
def announce (k : List Fq → Plan Fq) : Event × Lead :=
  let V := O.view c.view 3 (pack c.sums)
  let (V, P) := match k c.sums with
    | .coin f => (O.view V 14 (pack (List.ofFn (O.challenge V))), f (O.challenge V))
    | P => (V, P)
  if P matches .stop then { c with view := O.view c.view 3 (pack c.sums) }.vote else
  let d := { c with view := V }.round P
  d.send (3 :: pack c.sums ++ d.request.bytes) [] .running
/-- Adds the parts of the blocks whose groups answered in full, and asks again for the others. -/
def parts (k : List Fq → Plan Fq) (a : Answers) : Event × Lead :=
  let n := c.sums.length; let m := c.members.length; let G := c.request.group c.batch.f
  let size (b : ℕ) := b * n / m - (b - 1) * n / m
  let before (i b : ℕ) := ((c.request.blocks.filter fun b' => b' < b ∧ i ∈ G b').map size).sum
  let owed (x : ℕ × Bytes) := if x.2.head? = some 2 ∧ x.2.length = 1 + packedLen (before x.1 256) then unpack x.2 1 (before x.1 256) else none
  let got := a.filterMap fun x => (owed x).map (x.1, ·)
  let c : Lead := (c.name ((a.filter fun x => owed x = none ∧ x.2 ≠ [3] ∧ ¬ (c.log.length = 2 ∧ x.2.head? = some 11)).map (·.1))).object O a
  if (∃ x ∈ a, owed x = none ∧ x.2 = [3]) ∧ ¬ c.Objected then c.vote else
  let whole (b : ℕ) : Prop := ∀ i ∈ G b, i ∈ got.map (·.1)
  let missing := c.request.blocks.filter (¬ whole ·)
  let add (v : ℕ) : Fq := ((c.request.blocks.filter fun b => whole b ∧ (b - 1) * n / m ≤ v ∧ v < b * n / m).map
    fun b => ((got.filter (·.1 ∈ G b)).map fun x => x.2.getD (before x.1 b + (v - (b - 1) * n / m)) 0).sum).sum
  let c : Lead := { c with sums := c.sums.mapIdx fun v s => s + add v }
  if c.present.length < c.task.who.T ∨ c.steady.length ≤ 2 * c.batch.f then c.fail
  else if c.Objected then { c with request := { c.request with blocks := missing } }.askAnswers
  else if missing = [] then c.announce O k
  else let c := { c with request := ⟨c.steady, missing⟩ }; c.send (4 :: c.request.bytes) [] .running

/-- The statement of the current stage on a body. -/
def statement (body : Bytes) : Bytes :=
  let kind := if ¬ c.mode matches .running then 7 else match c.plan with
    | .echo _ => if c.locked then 3 else 1
    | _ => if c.locked then 3 + c.shown else 2
  O.digest 17 (byte kind :: c.batch.sid ++ (if kind = 7 then zeros 64 else c.view) ++ body)
/-- The senders among `g` but `l`, and the tag of each for `l`. The tags of an answer start at place `i`. -/
def tagsFor (g : Answers) (i l : ℕ) : Bytes :=
  let g := g.filter (·.1 ≠ l)
  putParties (g.map (·.1)) ++ g.flatMap fun x => cut x.2 (i + 32 * (c.members.idxOf l - if x.1 < l then 1 else 0)) 32
/-- The answer has the form of tags, one for each other member. -/
def Tags (b : Bytes) : Prop := b.head? = some 4 ∧ b.length = 1 + 32 * (c.members.length - 1)
/-- Passes on the tags of `T` or more members, as echoes (5) or votes (9), and names the senders of other answers. -/
def relay (a : Answers) (kind : ℕ) (then' : Lead → Lead) (mode : Mode) : Event × Lead :=
  let g := a.filter fun x => c.Tags x.2
  let c : Lead := c.name ((a.filter fun x => ¬ c.Tags x.2).map (·.1))
  if g.length < c.task.who.T then c.fail else
  (then' { c with vouched := (c.log.length, g.map fun x => (x.1, c.statement O (zeros 64)), 0) }).send [byte kind]
    (c.members.map (c.tagsFor g 1)) mode
/-- The sender with its vector of `n` shares, if `tags` bytes follow the vector. -/
def vector (kind n tags : ℕ) (x : ℕ × Bytes) : Option (ℕ × List Fq) :=
  if x.2.head? = some (byte kind) ∧ x.2.length = 1 + packedLen n + tags then (unpack x.2 1 n).map (x.1, ·) else none
/-- Names the senders of answers that hold no such vector. This stands also if the decoder fails. -/
def formed (a : Answers) (kind n tags : ℕ) : Lead := c.name ((a.filter fun x => vector kind n tags x = none).map (·.1))
/-- Decodes the vectors, and names the senders of false ones. -/
def decoded (a : Answers) (kind n tags : ℕ) : Option (List (ℕ × List Fq) × Lead) :=
  (dec c.batch.f n (a.filterMap (vector kind n tags))).map fun g =>
    (g, (c.formed a kind n tags).name ((a.map (·.1)).filter (· ∉ g.map (·.1))))
def value (g : List (ℕ × List Fq)) (n : ℕ) : List Fq := through ((g.take (c.batch.f + 1)).map (·.1)) (g.map (·.2)) 0 n
/-- A robust opening: the values, and for each member `f` vectors of others with the tags of all true senders. -/
def opening (a : Answers) (n : ℕ) : Option (List Fq × List Bytes × Lead) :=
  (c.decoded dec a 5 n (32 * (c.members.length - 1))).map fun (g, d) =>
    let f := c.batch.f; let kept := a.filter (·.1 ∈ g.map (·.1)); let o := c.value g n
    let said := kept.map fun x => (x.1, c.statement O (O.digest 19 (cut x.2 1 (packedLen n))))
    (o, c.members.map fun l => let base := ((kept.take (f + 1)).filter (·.1 ≠ l)).take f
        putParties (base.map (·.1)) ++ base.flatMap (cut ·.2 1 (packedLen n)) ++ c.tagsFor kept (1 + packedLen n) l,
      { d with view := O.view c.view 6 (pack o), vouched := (c.log.length, said, 1 + f + f * packedLen n) })
/-- Enters a node after an echo or an opening. A new set starts the public parts of its attempts. -/
def enter : Plan Fq → Lead
  | .lock k => { c with plan := k, locked := true }
  | .show v note k => if ¬ c.locked then { c with plan := .show v note k }
    else if note = [] then { c with plan := .show v note k, shown := c.shown + 1 }
    else
      let set := c.task.sharing.elim [] fun s => note.map fun (d, m) =>
        let mu := take 64 (H (take 64 (H (PK.of (s.rho, E s.rho) s.t).encode) ++ m))
        (if c.task.wide then Band.Engine.atLeast 3 (Band.Circuit.finish H (E s.rho) s.t 0 ⟨0, 0, 0, 0, 0, (d.getD · 0)⟩ mu)
          else Circuit.finish H (E s.rho) s.t 0 ⟨0, 0, 0, 0, (d.getD · 0)⟩ mu, fun j => -((d.getD j 0).val : ZMod 16))
      { c with plan := .show v note k, shown := 1, set }
  | P => { c with plan := P }
/-- Gives each attempt of the set its part of the opened values. The first opening fixes the high bits. -/
def feed (first : Bool) : List (Circ Fq (Option Sig) × Vec 6 (ZMod 16)) → List Fq → List (Circ Fq (Option Sig) × Vec 6 (ZMod 16))
  | (.ask r k, w) :: l, o => let n := (gatesOf r).length
    (k (o.take n), if first then fun j => w j + (Circuit.unpack 5 16 (o.getD · 0) j : ℕ) + 1 else w) :: feed first l (o.drop n)
  | x :: l, o => x :: feed first l o
  | [], _ => []
def shares (v : List Fq) (k : List Fq → Plan Fq) (a : Answers) : Event × Lead :=
  match c.opening O dec a v.length with
  | none => let d := c.formed a 5 v.length (32 * (c.members.length - 1)); if c.locked then d.fail else d.vote
  | some (o, own, d) =>
    let d := { d with set := feed (c.shown = 1) d.set o }
    let spent := { d with tried := d.tried + d.set.length }
    match k o with
    | .stop => if c.locked then (.exhausted spent.tried, { spent with mode := .over }) else d.vote
    | .lock P => if c.task.kind = .sign then (.ready, ((d.enter H E (.lock P)).send [6] own .running).2)
      else if P matches .stop then d.fail else (d.enter H E (.lock P)).send [6] own .running
    | .show v note P => ((if note = [] then d else spent).enter H E (.show v note P)).send [6] own .running
    | P => (spent.enter H E P).send [6] own .running
def running : Circ Fq (Option Sig) × Vec 6 (ZMod 16) → Bool | (.ask .., _) => true | _ => false
/-- The signature of the first attempt that still runs, from the decoded mask. -/
def signature (n : ℕ) (k : Plan Fq) (a : Answers) : Event × Lead :=
  (c.decoded dec a 10 n 0).elim (c.formed a 10 n 0).fail fun (g, d) =>
    let d := { d with view := O.view c.view 15 [], plan := k }
    let σ := do
      let s ← c.task.sharing
      let (.ask _ f, w) ← c.set.find? running | none
      let .ret (some σ) := f (c.value g n) | none
      assemble (PK.of (s.rho, E s.rho) s.t).encode σ.ct σ.z w
    σ.elim d.fail fun σ => (.signature σ c.tried, d)
def stored (rho : Rho) (t : Vec 6 Fq) (a : Answers) : Event × Lead :=
  if ¬ Ends rho then c.fail else
  let s := made O c.batch.sid c.view rho t
  let good (x : ℕ × Bytes) : Prop := x.2.head? = some 7 ∧
    c.task.who.signed O x.1 "gyre/certificate" (O.digest 6 (c.task.name O ++ (PK.of (rho, E rho) t).encode ++ s.name)) x.2.tail
  let g := a.filter good
  (if g.length < c.task.who.T then .failed else .key s (g.map (·.1)) (g.map (·.2.tail)),
    { c.name ((a.filter fun x => ¬ good x ∧ x.2 ≠ [7]).map (·.1)) with mode := .over })
def newcomers : ℕ := c.task.target.elim 0 (·.keys.length)
def given (a : Answers) : Event × Lead :=
  let n := c.newcomers; let size := kemBytes + packedLen 1280; let start := 1 + 64 * n + sigBytes
  let good (x : ℕ × Bytes) : Prop := x.2.head? = some 8 ∧ x.2.length = start + n * size ∧
    c.task.who.signed O x.1 "gyre/given" (O.digest 22 (c.task.name O ++ c.batch.sid ++ c.view ++ cut x.2 1 (64 * n)))
      (cut x.2 (1 + 64 * n) sigBytes) ∧ ∀ k < n, O.digest 23 (cut x.2 (start + k * size) size) = cut x.2 (1 + 64 * k) 64
  let g := a.filter good
  (if g.length ≤ 2 * c.batch.f then .failed else .gifts, { c.name ((a.filter (¬ good ·)).map (·.1)) with gifts := g, mode := .over })
/-- The seed and dealing of member number `k`, if the seed gives its header and its answer to objections. -/
def dealtAgain (a : Answers) (k : ℕ) : Option (Bytes × Dealing) := do
  let i := c.members.getD k 0
  let x ← a.find? fun x => x.1 = i ∧ x.2.head? = some 6 ∧ x.2.length = 33
  let seed := x.2.tail
  let d := c.batch.deal O i seed (c.batch.listed.mapIdx fun j l => if (l, i) ∈ c.batch.objections then c.batch.fresh O seed i l
    else cut (c.seals.getD k []) (j * sealBytes) sealBytes)
  if d.header = c.headers.getD k [] ∧ (c.objections ≠ [] → ∀ e ∈ c.log[2]?, ∀ y ∈ e.replies.getD (c.place i) none,
    O.digest 24 (12 :: (c.objections.filter (·.2 = i)).flatMap fun z => c.batch.fresh O seed i z.1) = y) then some (seed, d) else none
/-- Each recorded answer before the call for votes is the one that the replayed member gives. -/
def Faithful (x : Member) : Prop := ((List.range' 1 (c.log.length - 3)).foldl (fun (s : Prop × Member) k =>
  let y := s.2.step O H E Ends none (c.frame k x.me)
  (s.1 ∧ ∀ e ∈ c.log[k]?, ∀ r ∈ e.replies.getD (c.place x.me) none, ∃ b, y.1 = .ok b ∧ O.digest 24 b = r, y.2)) (True, x)).1
/-- Names each member whose seed fails, and if there is none, each member whose later answers differ from a replay. -/
def replay (a : Answers) : Event × Lead :=
  let l := (List.range c.members.length).map (c.dealtAgain O a)
  let d := (c.members.zip l).foldl (fun d x => if x.2.isSome then d else d.missed a x.1) c
  (if none ∈ l then d else d.name (((c.members.zip l).filter fun x => ∃ y ∈ x.2, ¬ c.Faithful O H E Ends
    (replayed c.task x.1 c.batch y.1 y.2 ((c.members.zip l).map fun z =>
      z.2.elim [] fun y => O.dealtKey y.1 c.batch.sid z.1 x.1))).map (·.1))).fail

/-- Strikes a request to sign that fewer than `T` members echoed. Those that may have taken it are left behind. -/
def strike : Event × Lead :=
  let d := c.members.foldl (fun d i => let k := d.place i
    if d.sent.getD k 0 = d.log.length then
      { d with sent := d.sent.set k (d.log.length - 1), behind := d.behind.set k (d.behind.getD k false || i ∉ d.lacking) } else d) c
  if (d.members.filter fun i => ¬ d.behind.getD (d.place i) false ∧ ¬ d.book.lied.getD (i - 1) false).length < d.task.who.T then d.fail
  else (.declined, { d with log := d.log.dropLast, view := d.idle.1, plan := d.idle.2 })
/-- Takes the replies to the last deliveries, in any order. A locked batch that waits for a message takes none. -/
def incoming (replies : List (ℕ × Option Bytes)) : Event × Lead :=
  if c.mode matches .running ∧ c.locked ∧ (c.plan matches .ask _ ∨ c.plan matches .stop) then (.ready, c) else
  if c.mode matches .over then (.failed, c) else
  let replies := c.served.map fun i => (i, ((replies.filter (·.1 = i)).findSome? (·.2)).filter (· ≠ []))
  if c.side matches .attest then c.attested O replies else
  let (a, c) := c.sort O replies
  if c.side matches .none ∧ (a.length < c.task.who.T ∨ c.mode matches .seeds ∨ (c.mode matches .running ∧ ¬ c.locked ∧ c.plan matches .show ..)) ∧
      c.lacking ≠ [] ∧ c.vouched.1 + 1 = c.log.length then
    (.next, { c with held := a, side := .attest }) else
  let (a, c) := if c.side matches .again then
    (c.held.merge a fun x y => x.1 < y.1, { c.name c.lacking with held := [], side := .none }) else (a, c)
  match c.mode, c.plan with
  | .dealing, _ => c.dealt O H E a
  | .answers, _ => c.answered a
  | .votes, _ => c.relay O a 9 id .seeds
  | .seeds, _ => c.replay O H E Ends a
  | .running, .sum _ k => c.parts O k a
  | .running, .echo k => if c.locked ∧ c.task.kind = .sign ∧ a.length < c.task.who.T then c.strike else
    let c := c.object O a
    if c.Objected then c.askAnswers else if ¬ c.locked ∧ ∃ x ∈ a, x.2 = [3] then c.vote
    else c.relay O a 5 (fun d => { d with view := O.view d.view 5 [] }.enter H E k) .running
  | .running, .show v _ k => c.shares O H E dec v k a
  | .running, .tell v k => if c.task.kind = .reshare then c.given O a else c.signature O E dec assemble v.length k a
  | .running, .store rho t _ => c.stored O E Ends rho t a
  | _, _ => c.fail
/-- The approvals as a member reads them. -/
def _root_.Gyre.Party.Task.approvals (x : Task) (b : Bytes) : Option ℕ := (replayed x 0 ⟨[], [], [], [], 0, 0⟩ [] ⟨[], [], []⟩ []).approvals O b
/-- Asks a locked batch to sign a formatted message, with the signed approvals of the listed parties if there are any. -/
def sign (m : Bytes) (parties : List ℕ) (approvals : List Bytes) : Bool × Lead := match c.mode, c.plan with
  | .running, .ask k => let head := putParties parties ++ approvals.flatten
    if 128 < parties.length ∨ (parties ≠ [] ∧ c.task.approvals O (head ++ m) ≠ some head.length) then (false, c) else
    (true, ({ c with view := O.view c.view 7 m, idle := (c.view, c.plan), tried := 0, plan := k m, set := [] }.send
      (if parties = [] then 7 :: m else 10 :: head ++ m) [] .running).2)
  | _, _ => (false, c)
def giftHead (n : ℕ) : Bytes := c.batch.sid ++ c.view ++ putParties ((c.gifts.take n).map (·.1))
/-- The message for each newcomer, and the proof that an old share may go. -/
def parcels : Answers := let size := kemBytes + packedLen 1280; let head := 64 * c.newcomers + sigBytes
  (upTo c.newcomers).map fun j => (j, c.giftHead c.gifts.length ++ c.gifts.flatMap fun x =>
    cut x.2 1 head ++ cut x.2 (1 + head + (j - 1) * size) size)
def erasure (receipts : List Bytes) : Bytes := c.giftHead (c.batch.f + 1) ++
  (c.gifts.take (c.batch.f + 1)).flatMap (cut ·.2 1 (64 * c.newcomers + sigBytes)) ++ receipts.flatten
end Lead
/-- Lists up to `T + f` parties with valid hellos that the book neither names nor marks as gone, with the objections among them. -/
def lead (x : Task) (book : Book) (hellos : List (Option Bytes)) : Option Lead := do
  if ¬ (x.Valid O ∧ hellos.length = x.who.keys.length ∧ book.lied.length = hellos.length) then none
  let listed := (x.who.all.filter fun i => ¬ book.lied.getD (i - 1) false ∧ ¬ book.silent.getD (i - 1) false ∧ ¬ book.gone.getD (i - 1) false ∧
    ∃ h ∈ hellos.getD (i - 1) none, h.length = helloHead + sigBytes ∧ O.validKey (cut h 64 kemBytes) ∧
      x.who.signed O i "gyre/hello" (helloText O (x.name O) i (h.take helloHead)) (h.drop helloHead)).take (x.who.T + x.who.f)
  let start := putParties listed ++ listed.flatMap (fun i => (hellos.getD (i - 1) none).getD []) ++
    (book.objections.filter fun r => (r.getD 0 0).val ∈ listed ∧ (r.getD 1 0).val ∈ listed).flatten
  let B ← batchOf O x start
  some (Lead.send ⟨x, book, B, listed, [], [], [], [], listed.map fun _ => 0, listed.map fun _ => 0, listed.map fun _ => false,
    listed.map fun _ => false, zeros 64, .none, [], [],
    (0, [], 0), .dealing, .stop, false, 0, [], ⟨[], []⟩, [], 0, [], (zeros 64, .stop)⟩ (1 :: start) [] .dealing).2
end Gyre.Party
