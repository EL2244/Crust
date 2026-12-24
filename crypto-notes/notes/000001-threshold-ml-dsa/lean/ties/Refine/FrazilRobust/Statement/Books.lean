import Refine.FrazilRobust.Statement.Watch
import RobustTables.Statement.Counts
import Rust.FrazilRobust.Funs.CoordinatorRound
/-! # The books of the coordinator

Section 8 of specs/frazil-robust.md: named and late holders, items in stock, owed parts, letters, and the start and end of a list. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open frazil_robust.watch (Watch Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice)
open frazil_robust.coordinator.trial (Exhibit)
open frazil.coordinator (Schedule)
open seed_engine.firm.account.prover (Account)
open Refine.SeedEngineFirm (Board entryIn IsRoster)

/-! ## The state -/
/-- Named and late holders. -/
structure Blamed where (named late : ℕ := 0)
def Blamed.any (b : Blamed) : ℕ := b.named ||| b.late
def Blamed.join (a b : Blamed) : Blamed := ⟨a.named ||| b.named, a.late ||| b.late⟩
/-- Answers by holder. Among the holders l that fail a test, those with an answer are named and the others are late. -/
abbrev Got := List (Option Bytes)
def Got.at (got : Got) (j : ℕ) : Bytes := got[j]?.join.getD []
def Got.blame (got : Got) (l : List ℕ) (bad : ℕ → Prop) : Blamed :=
  ⟨those l fun j => bad j ∧ got[j]?.join.isSome, those l fun j => bad j ∧ got[j]?.join = none⟩
/-- What a signer has sent: elements in the clear by kind, the terms of each opened body with the chain over it, its chain, and at a pass its key
and its points Z. -/
structure Voice where
  sent : List Both
  terms : List (List K × Bytes)
  chain : Option Bytes
  accept : Bytes
  bundles : List ℕ
deriving Inhabited
/-- A list, in work or ended. -/
structure Course where
  tale : Tale
  mu : Bytes
  coin : Ident
  positions : List (Ident × Ident)
  digests : List (Bytes × Ident)
  picks : List Chosen
  voices : List Voice
  missed : ℕ
  shown : Option (ℕ × ℕ)
  cut : ℕ
  e : List ℕ
/-- (Z1): its bytes, the sums by holder, the points of (Z2) by holder if it is the second one, and the events so far. -/
structure Summing where
  v : Bytes
  sums : List (List F)
  places : List (List ℕ)
  blame : Blamed
/-- What accounts end, and the job in work. -/
inductive Ending | batch (s : items.Source) (last : Bytes) | lanes (c : Course) (z : Summing) | dispute (c : Course)
inductive Work
  | none
  | salts (o : items.Order) (U : ℕ)
  | batch (w : Watch)
  | list (c : Course)
  | lanes (c : Course) (z : Summing)
  | places (c : Course) (b : Blamed)
  | dispute (c : Course) (x : Feud)
  | signs (c : Course) (x : Feud) (j l ring : ℕ) (u v : Bytes)
  | pair (c : Course) (x : Feud) (ring : ℕ) (claims : List SeedEngineFirm.Entry) (request : Bytes)
  | trial (I : Inquiry) (accounts : Option (List Account)) (b : Blamed) (e : Ending)
  | exhibit (x : Exhibit)
/-- Lists, masked positions, bodies, tested positions, passes, refused releases, spent items, disputes, rounds of accounts, events, lost batches. -/
structure Score where (lists masked bodies tested passed refused : ℕ) (spent : List ℕ) (disputes trials events lost : ℕ)
structure Office where
  schedule : Schedule
  key : Bytes
  drawn : ℕ
  broken : Bool
  named : ℕ
  (late stays : List ℕ)
  batches : List (Stored × ℕ × ℕ)
  free : List (List Ident)
  owed : List (List Part)
  (number asked : ℕ)
  counted : List ℕ
  written : ℕ
  work : Work
  beside : Option (Course × Got)
  task : Option Bytes
  signing : Bool
  docket : List Exhibit
  (riding again : List (List Part))
  choice : Choice
  certificates : List (ℕ × Bytes)
  score : Score
/-- What the coordinator does next, with the number and the letters. -/
inductive Said | send (n : ℕ) (l : List (ℕ × Bytes)) | deliver (n : ℕ) (l : List (ℕ × Bytes)) | signed (σ : Bytes) (n : ℕ) (l : List (ℕ × Bytes)) | empty

/-! ## Readings -/
def blamed (b : coordinator.Blame) : Blamed := ⟨b.named.val, b.late.val⟩
def gotIn (l : List (Option (alloc.vec.Vec U8))) : Got := l.map (·.map (bytes ·.val))
def IsVoice (s : coordinator.run.Signer) (v : Voice) : Prop := (∀ x ∈ s.sent.val, RedSix x.p.val) ∧ v =
  ⟨s.sent.val.map both, s.terms.val.map fun x => (elsK x.1.val, bytes x.2.val), s.chain.map (bytes ·.val), bytes s.accept.val, nats s.bundles.val⟩
def IsCourse (r : coordinator.run.Run) (c : Course) : Prop := List.Forall₂ IsChosen r.picks.val c.picks ∧ List.Forall₂ IsVoice r.signers.val c.voices ∧
  c = ⟨tale r.story, bytes r.mu.val, ident r.coin, Desk.pairs r.positions.val, r.digests.val.map fun x => (bytes x.1.val, ident x.2), c.picks, c.voices,
    r.missed.val, r.shown.map fun s => ((nats s.val)[0]!, (nats s.val)[1]!), r.cut.val, nats r.e.val⟩
def IsSumming (z : coordinator.after.Sums) (y : Summing) : Prop := (∀ s ∈ z.sums.val, RedF s.val) ∧
  y = ⟨bytes z.late.val, z.sums.val.map (elsF ·.val), z.places.val.map (nats ·.val), blamed z.blame⟩
def IsEnding : coordinator.trial.Then → Ending → Prop
  | .Batch w, .batch s last => w.source = s ∧ bytes w.digest.val = last
  | .Lanes r z, .lanes c y => IsCourse r c ∧ IsSumming z y
  | .Dispute r, .dispute c => IsCourse r c
  | _, _ => False
def IsWork : coordinator.Job → Work → Prop
  | .None, .none => True
  | .Salts o U, .salts o' V => o = o' ∧ U.val = V
  | .Batch w, .batch y => w = y
  | .List r, .list c => IsCourse r c
  | .After r (.Lanes z), .lanes c y => IsCourse r c ∧ IsSumming z y
  | .After r (.Places b), .places c y => IsCourse r c ∧ blamed b = y
  | .After r (.Dispute q), .dispute c x => IsCourse r c ∧ feud q = x
  | .After r (.Signs q e n s), .signs c x j l ring u v => IsCourse r c ∧ (feud q, pairIn e, n.val, owned s.val) = (x, (j, l), ring, [u, v])
  | .After r (.Pair q n s b), .pair c x ring claims request => IsCourse r c ∧ (feud q, n.val, s.val.map entryIn, bytes b.val) = (x, ring, claims, request)
  | .Trial t, .trial I a b e => (t.inquiry, t.accounts.map (·.val), blamed t.blame) = (I, a, b) ∧ IsEnding t.«then» e
  | .Exhibit x, .exhibit y => x = y
  | _, _ => False
def scoreIn (n : coordinator.Counts) : Score := ⟨n.lists.val, n.masked.val, n.bodies.val, n.tested.val, n.passed.val, n.refused.val, nats n.spent.val,
  n.disputes.val, n.trials.val, n.events.val, n.lost.val⟩
def lettersIn (l : coordinator.Letters) : ℕ × List (ℕ × Bytes) := (l.number.val, l.«to».val.map fun x => (x.1.val, bytes x.2.val))
def said : coordinator.Turn → Said
  | .Send l => .send (lettersIn l).1 (lettersIn l).2
  | .Deliver l => .deliver (lettersIn l).1 (lettersIn l).2
  | .Signed σ l => .signed (bytes σ.val) (lettersIn l).1 (lettersIn l).2
  | .Empty => .empty
/-- C holds the state O for the group g, the terms t and the keys B. -/
structure IsOffice (g : Group) (t : Terms) (B : Board) (C : Coordinator) (O : Office) : Prop where
  fixed : C.group = g ∧ C.terms = t ∧ IsRoster C.roster B ∧ HasTable C.table g ∧ Mldsa.IsPublic C.verifier (bytes g.pk.val)
  work : IsWork C.job O.work ∧ Option.Rel (fun a b => IsCourse a.1 b.1 ∧ gotIn a.2.val = b.2) C.beside O.beside
  rest : let parts (v : alloc.vec.Vec (alloc.vec.Vec (U8 × alloc.vec.Vec U8))) := v.val.map (partsIn ·.val)
    O = ⟨C.schedule, bytes C.coins.1.val.val, C.coins.2.val, C.broken, C.named.val, nats C.late.val, nats C.stays.val,
      C.batches.val.map fun x => (x.1, x.2.1.val, x.2.2.val), C.free.val.map (·.val.map ident), parts C.owed, C.number.val, C.asked.val, nats C.counted.val,
      C.written.val, O.work, O.beside, C.task.map (bytes ·.val), C.signing, C.docket.val, parts C.riding, parts C.again, C.choice,
      C.certificates.val.map fun x => (x.1.val, bytes x.2.val), scoreIn C.counts⟩

namespace Office
variable (g : Group) (O : Office)
/-! ## Holders, items and owed parts -/
def unnamed : ℕ := (everyone g.profile).ldiff O.named
def active : ℕ := (O.unnamed g).ldiff (setOf O.late)
def Busy : Prop := O.broken ∨ O.work ≠ .none
/-- The batch of an item, what is kept of an attempt, and the holders that may sign on an item. -/
def place (x : Ident) : Option ℕ := O.batches.findIdx? fun b => bytes b.1.digest.val = x.1
def stored (x : Ident) : Option (Stored × ℕ × ℕ) := (O.place x).bind (O.batches[·]?)
def kept (x : Ident) : Option Kept := (O.stored x).bind (·.1.attempts.val[x.2]?.join)
def left (x : Ident) : ℕ := (O.stored x).elim 0 (·.2.2)
def owe (U kind : ℕ) (b : Bytes) : Office := { O with owed := O.owed.mapIdx fun j l => if U.testBit j then l ++ [(kind, b)] else l }
/-- Abandon is owed to the holders of U that are owed none yet. No claim shows that a holder is then owed one at most, or that it lies among
the 255 parts ahead of the next salt. -/
def oweAbandon (U : ℕ) : Office :=
  { O with owed := O.owed.mapIdx fun j l => if U.testBit j ∧ ∀ x ∈ l, x.1 ≠ 6 then l ++ [(6, [])] else l }
/-- An item is spent. The preparers are told to drop a batch that is used up. -/
def spend (kind : ℕ) (x : Ident) : Office := ((O.place x).bind fun i => O.batches[i]?.map (i, ·)).elim O fun b =>
  let N := { O with score.spent := O.score.spent.modify kind (· + 1) }
  if b.2.2.1 = 1 then { N with batches := O.batches.eraseIdx b.1 }.owe (crew b.2.1.source) 7 (nameBytes 8 x ++ [3])
  else { N with batches := O.batches.set b.1 (b.2.1, b.2.2.1 - 1, b.2.2.2) }
/-- Holders leave the queue, the first one with the fewest stays first, until room are left. -/
def trim (stays : List ℕ) (room : ℕ) (l : List ℕ) : List ℕ :=
  (fun l => l.eraseP fun i => ∀ k ∈ l, stays[i]! ≤ stays[k]!)^[l.length - room] l
def queue (new : List ℕ) : Office := let room := g.profile.f.val - card O.named
  let x := new.foldl (fun x j => (trim x.2 room x.1 ++ [j], x.2.modify j (· + 1))) (O.late.filter (¬ O.named.testBit ·), O.stays)
  { O with late := trim x.2 room x.1, stays := x.2 }
/-- Free items on which fewer than T preparers are left are spent. -/
def sift (kind : ℕ) : Office := O.free[kind]!.foldl (init := { O with free := O.free.set kind [] }) fun N x =>
  if g.profile.t.val ≤ card (N.left x) then { N with free := N.free.modify kind (· ++ [x]) } else N.spend kind x
/-- **Events.** If more than f holders would be named it names none and stops. Else it names, queues and strikes them. -/
def settle (b : Blamed) : Office :=
  let hit := b.any &&& O.active g; let named := O.named ||| b.named
  if g.profile.f.val < card named then { O with broken := true } else
  let N := { O with named }.queue g (rising (hit.ldiff named))
  let struck := N.batches.map fun x => (x.1, x.2.1, x.2.2.ldiff b.any)
  let N := { N with score.events := N.score.events + card hit, batches := struck }
  let N := ((N.sift g 0).sift g 1).sift g 2
  let clear (l : List (List Part)) := l.mapIdx fun j x => if named.testBit j then [] else x
  { N with owed := clear N.owed, again := clear N.again }
/-- The next 32 bytes of the coins, on the value x. -/
def draw (x : Bytes) : Office × Bytes := ({ O with drawn := O.drawn + 1 }, short O.key "frazil-robust/coins" (le 8 (O.drawn + 1) ++ x))

/-! ## Letters -/
/-- The body for the holder with rank i, among one body for each or one for all. -/
def bodyFor (bodies : List Bytes) (i : ℕ) : Bytes := bodies[if bodies.length = 1 then 0 else i]!
/-- Letters with up to 255 parts that ride again or are owed, and one part. written holds all holders for which a letter was formed. -/
def send (w : Work) (U kind : ℕ) (bodies : List Bytes) : Office × Said :=
  let x := (rising U).zipIdx.foldl (init := (O, [])) fun x a =>
    let j := a.1; let due := x.1.again[j]! ++ x.1.owed[j]!; let parts := due.take 255 ++ [(kind, bodyFor bodies a.2)]
    ({ x.1 with again := x.1.again.set j [], owed := x.1.owed.set j (due.drop 255), counted := x.1.counted.set j (parts.countP (Answered ·.1))
                riding := x.1.riding.set j (parts.filter (¬ Answered ·.1)) }, x.2 ++ [(j, sealUp parts)])
  ({ x.1 with work := w, asked := U, number := O.number + 1, written := x.1.written ||| U }, .send (O.number + 1) x.2)
/-- With no work open, up to 256 owed parts go to each active holder, and all but take and abandon ride once more. -/
def rest : Office × ℕ × List (ℕ × Bytes) := if O.work ≠ .none then (O, O.number, []) else
  let x := ((rising (O.active g)).filter (O.owed[·]! ≠ [])).foldl (init := (O, [])) fun x j => let parts := x.1.owed[j]!.take 256
    ({ x.1 with owed := x.1.owed.modify j (·.drop 256), again := x.1.again.modify j (· ++ parts.filter (6 < ·.1)), written := x.1.written ||| 2 ^ j },
      x.2 ++ [(j, sealUp parts)])
  ({ x.1 with number := O.number + 1 }, O.number + 1, x.2)

/-! ## The start and the end of a list -/
def usable (kind S : ℕ) : List Ident := O.free[kind]!.filter fun x => S &&& O.left x = S
/-- T members of a set, the chosen signers first. -/
def pick (U : ℕ) : ℕ := setOf ((rising (U &&& O.choice.signers.val) ++ rising (U.ldiff O.choice.signers.val)).take g.profile.t.val)
/-- A position enters the view with its public terms and its d_a. -/
def enter (y : Tale × List (Bytes × Ident)) (x : Ident × Ident) : Option (Tale × List (Bytes × Ident)) := do
  let a ← O.stored x.1
  let k ← O.stored x.2
  let m ← O.kept x.1
  let u := y.1.enter a.1.source; let v := u.2.enter k.1.source
  pure ({ v.2 with seats := v.2.seats ++ [⟨(u.1, x.1.2), (v.1, x.2.2), nats m.shown.val, k.1.kits.val[x.2.2]?.elim (0, 0) toldIn⟩] },
    y.2 ++ [(bytes m.d.val, x.2)])
/-- A list for the signers S on the oldest free items, with the body of its first part. -/
def start (μ : Bytes) (S : ℕ) : Option (Office × Course × Bytes) := do
  let count := min (min O.schedule.length.val (O.usable 0 S).length) (O.usable 1 S).length
  let coin ← if count < O.schedule.least.val then none else (O.usable 2 S).head?
  let positions := ((O.usable 0 S).zip (O.usable 1 S)).take count
  let first := (Tale.empty S).enter (← O.stored coin).1.source
  let y ← positions.foldlM O.enter ({ first.2 with coin := (first.1, coin.2) }, [])
  let taken := [positions.map (·.1), positions.map (·.2), [coin]]
  pure ({ O with free := List.zipWith (fun l u => l.filter (· ∉ u)) O.free taken, score.lists := O.score.lists + 1 },
    ⟨{ y.1 with first := listDigest g S μ coin y.2 }, μ, coin, positions, y.2, [],
      .replicate g.profile.t.val ⟨.replicate 5 ⟨[], []⟩, [], none, [], []⟩, 0, none, 0, []⟩, (Desk.listEntry g.profile S coin positions).tail)
/-- A list on the first free attempt whose preparers that are left give one. -/
def list (μ : Bytes) : Office × Said :=
  (O.free[0]!.findSome? fun x => if card (O.left x) < g.profile.t.val then none else O.start g μ (O.pick g (O.left x))).elim (O, .empty) fun x =>
    x.1.send (.list x.2.1) x.2.1.tale.signers 8 [x.2.2]
/-- The attempts from position keep on and their unmasked kits are free again, and all other items are spent, from the last position down. -/
def finish (c : Course) (keep : ℕ) : Office :=
  let back := [(c.positions.drop keep).map (·.1), (c.positions.drop (max keep c.picks.length)).map (·.2), []]
  (c.positions.zipIdx.reverse.foldl (init := { O with free := List.zipWith (· ++ ·) back O.free }) fun (N : Office) x =>
    let N := if x.2 < keep then N.spend 0 x.1.1 else N
    if x.2 < max keep c.picks.length then N.spend 1 x.1.2 else N).spend 2 c.coin
def erase (c : Course) : Office := O.owe c.tale.signers 12 (nameBytes 8 c.coin)
/-- **What follows a job:** a call for a certificate, the next list, or what is owed. -/
def next : Office × Said := let N := { O with work := .none }
  match N.docket.getLast? with
  | some x => { N with docket := N.docket.dropLast }.send (.exhibit x) (N.unnamed g) 22 [bytes x.body.val]
  | none => match N.task.filter fun _ => N.signing with
    | some μ => N.list g μ
    | none => let x := N.rest g; (x.1, .deliver x.2.1 x.2.2)
def dismiss (c : Course) (b : Blamed) : Office × Said := ((O.erase c).settle g ⟨b.named ||| c.cut, b.late⟩).next g
/-- A batch is lost. Its preparers abandon it, and spend it if it was locked. -/
def lose (s : items.Source) (last : Bytes) (b : Blamed) : Office × Said :=
  let N := { O with score.lost := O.score.lost + 1 }.oweAbandon (crew s)
  ((if last = zeros 64 then N else N.owe (crew s) 7 (nameBytes 8 (last, 0) ++ [3])).settle g b).next g
/-- The signature ends the task. -/
def signed (σ : Bytes) : Office × Said := let x := { O with task := none }.rest g; (x.1, .signed σ x.2.1 x.2.2)
end Office

open _root_.RobustTables in
/-- **The queue and the count of events are those of the model,** for the named holders, queued ones first, and then the late ones that were active. -/
def QueueJoined : Prop := ∀ (g : Group) (O : Office) (b : Blamed), let n := g.profile.n.val; let f := g.profile.f.val
  n ≤ 32 → O.stays.length = n → O.named < 2 ^ n → b.any < 2 ^ n → O.late.Nodup → (∀ j ∈ O.late, j < n ∧ ¬ O.named.testBit j) →
  card O.named + O.late.length ≤ f → card (O.named ||| b.named) ≤ f →
  let line (N : Office) : Line ℕ := ⟨members N.named, N.late, fun j => N.stays.getD j 0⟩
  let faults := ((rising b.named).filter (· ∈ O.late) ++ (rising b.named).filter (· ∉ O.late)).map Fault.named ++
    (rising ((b.late &&& O.active g).ldiff b.named)).map Fault.late
  line (O.settle g b) = faults.foldl (Line.step f) (line O) ∧ (O.settle g b).score.events = O.score.events + Line.events f (line O) faults

end Refine.FrazilRobust
