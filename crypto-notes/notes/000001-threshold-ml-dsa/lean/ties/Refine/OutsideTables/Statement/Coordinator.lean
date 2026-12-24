import Refine.OutsideTables.Statement.Signer
import Refine.Frazil.Statement.Coordinator
import Rust.OutsideTables.Funs.Coordinator
/-! # The coordinator

Sections 3 to 5 of specs/outside-tables.md, as the coordinator follows them. A board holds what changes between calls. A round has no
value if a stream runs dry. The plan of a batch and the calls of the relay are taken as they return.

Where that file is silent, these are the choices of the code: the schedule of lists, the usual batch, the turn of the next batch, the
counts, a Show and a new list after a pass whose signature Verify refuses, and a request that replaces the batch in work. -/
noncomputable section
namespace Refine.OutsideTables.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes)
open Refine.Mldsa (IsPublic)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Chosen IsChosen HasTable Serves Try must drawn residues ceilDiv chunk)
open Refine.Frazil.Desk (shownBytes signature batchName)

/-! ## The board -/
/-- A batch, with the number of its items that are not spent. -/
structure Stored where (rid : Bytes) (order : Order) (handed : Handed) (left : ℕ)
/-- An enrolled set, its free attempts, kits and coins, and the entries that it is owed, the oldest first. -/
structure Pool where (S : ℕ) (key : Keyed) (attempts kits coins : List Item) (owed : List Bytes)
/-- A list in work: the sums under Mask and Open, the positions asked to Open and to Answer, the tokens of a pass, the sum under Respond,
the entries that went ahead of List, and the kinds and positions of the entries that wait for answers. -/
structure Live where
  pool : ℕ
  coin : Item
  positions : List (Item × Item)
  first : Bytes
  seeds : Bytes := []
  picks : List Chosen := []
  numbers : List ℕ := []
  checks : List Vals := []
  (opened answered : ℕ := 0)
  pass : Option Vals := none
  response : List ℕ := []
  owed : List Bytes
  last : List (ℕ × ℕ)
structure Tally where (lists masked tested passed : ℕ) (spent : List ℕ)
structure Board where
  schedule : Schedule
  counts : Tally := ⟨0, 0, 0, 0, [0, 0, 0]⟩
  pools : List Pool := []
  batches : List Stored := []
  work : Option (Order × Bytes × Relay) := none
  turn : ℕ := 0
  /-- The pool and μ. -/
  message : Option (ℕ × Bytes) := none
  run : Option Live := none
inductive Next | list (message : Bytes) | step (message : Bytes) | signed (sig : Bytes) | empty
abbrev Move (α : Type) := Except Abort α × Board
def Suits (s : Schedule) : Prop := 0 < s.least.val ∧ s.least.val ≤ s.length.val ∧ s.length.val ≤ 16 ∧ s.width.val ≤ 16
/-- An entry: its kind, a short name, a position and what it tells. -/
def entry (kind : ℕ) (x : Item) (i : ℕ) (told : Bytes) : Bytes := le 1 kind ++ x.short ++ le 1 i ++ told
/-- The byte b and the tokens for b. -/
def showBytes (p : Profile) (b : ℕ) (κ : Vals) : Bytes := le 1 b ++ (List.range (keepers p)).flatMap fun k => kBytes (κ.2 (2 * k + b))
def itemsOf (rid : Bytes) (kind n : ℕ) : List Item := (List.range n).map (⟨rid, kind, ·⟩)
/-- All entries but the newest n, and the newest n. -/
def older (n : ℕ) (l : List Bytes) : List Bytes := l.take (l.length - n)
def newest (n : ℕ) (l : List Bytes) : List Bytes := l.drop (l.length - n)

namespace Board
variable (g : Record) (b : Board)
def poolOf (S : ℕ) : Option ℕ := b.pools.findIdx? (·.S = S)
def inPool (i : ℕ) (f : Pool → Pool) : Board := { b with pools := b.pools.modify i f }
def batchOf (x : Item) : Option Stored := b.batches.find? (·.rid = x.rid)
def kept (x : Item) : Option Kept := (b.batchOf x).bind (·.handed.attempts[x.index]?)
def kit (x : Item) : Option (Vals × Vals) := (b.batchOf x).bind (·.handed.kits[x.index]?)
def keepersOf (x : Item) : List ℕ := (b.batchOf x).elim [] fun s => OutsideTables.keepersOf g.profile s.order.turn.val x.index

/-! ## Enrolment and batches -/
def enrolled (S : ℕ) (m : List Bytes) : Move Unit :=
  if ¬ Admitted g.profile S ∨ b.poolOf S ≠ none then (.error .Order, b) else match enrolSums g.profile S m with
    | .ok key => (.ok (), { b with pools := b.pools ++ [⟨S, key, [], [], [], []⟩] })
    | .error e => (.error e, b)
/-- The usual numbers of kits and coins for a batch with these attempts. -/
def usual (x : Pool) (attempts : ℕ) : List ℕ :=
  let s := b.schedule; let κ := slots g.profile; let used := x.attempts.length + attempts + 1 - s.least.val
  let kits := ceilDiv (used * if s.width.val = 0 then 72 else 18 + 15 * s.width.val) 32 + s.least.val
  [attempts, min (ceilDiv (kits - x.kits.length) κ * κ) (512 / κ * κ), min (ceilDiv (used * 5) 8 - x.coins.length) 128]
/-- The request, from the salts of the helpers and then of the signers. -/
def requestFor (o : Order) (salts : List Bytes) : Bytes := let M := g.profile.m.val
  bytes g.kid.val ++ bytes g.group.setup.val ++ le 4 (setOf (everyone g.profile)) ++ le 4 0 ++ le 4 (16 + 64 * g.profile.t.val) ++
    orderBytes o ++ (salts.drop M).flatten ++ (salts.take M).flatten
/-- The message of Take for each signer, and the new items. -/
def add (rid : Bytes) (o : Order) (m : List Bytes) : Except Abort (List Bytes × Board) := do
  let i ← orElse .Order (b.poolOf o.signers.val)
  let h ← handSums g.profile o m
  need (∀ s ∈ b.batches, s.rid.take 8 ≠ rid.take 8) .Used
  pure (h.macs.map ((h.attempts.flatMap fun k => shownBytes k.w ++ k.shown) ++ h.coins.flatten ++ ·),
    { b.inPool i fun x => { x with attempts := x.attempts ++ itemsOf rid 0 (count o 0), kits := x.kits ++ itemsOf rid 1 (count o 1)
                                   coins := x.coins ++ itemsOf rid 2 (count o 2) } with
      batches := b.batches ++ [⟨rid, o, h, count o 0 + count o 1 + count o 2⟩], turn := (b.turn + count o 0) % g.profile.m.val })
/-- Drops the batches that are used up, and owes pool i a Spend for each. -/
def sweep (i : ℕ) : Board :=
  { b.inPool i fun x => { x with owed := x.owed ++ (b.batches.filter (·.left = 0)).map fun s => entry 8 ⟨s.rid, 0, 0⟩ 3 [] } with
    batches := b.batches.filter (·.left ≠ 0) }
def discard : Board :=
  { b with pools := b.pools.map fun x => ⟨x.S, x.key, [], [], [], []⟩, batches := [], run := none, message := none }
/-- Messages of up to 256 entries, the newest first. -/
def alone (l : List Bytes) : List Bytes := (List.range (ceilDiv l.length 256)).map fun k => (newest 256 (older (256 * k) l)).flatten
def retire (S : ℕ) : Move (List Bytes) := match b.poolOf S, b.run with
  | some i, none =>
    let b' := sweep ({ b with batches := b.batches.map fun s : Stored => if s.order.signers.val = S then { s with left := 0 } else s }.inPool i
      fun x => { x with attempts := [], kits := [], coins := [] }) i
    (.ok (alone (b'.pools[i]?.elim [] (·.owed))), b'.inPool i fun x => { x with owed := [] })
  | _, _ => (.error .Order, b)

/-! ## Lists -/
/-- The end of a list. After a pass the later attempts and their unmasked kits are free again and go first, and all else is spent. The
entries ahead of a List with no answers are owed again. -/
def ends (f : Live) (pass : Option Vals) : Board :=
  let n := f.positions.length; let a := pass.elim n fun _ => f.answered; let k := pass.elim n fun _ => f.picks.length
  let last := pass.elim (entry 7 f.coin 0 []) fun κ => entry 6 f.coin (f.answered - 1) (showBytes g.profile 1 κ)
  let spent := f.coin :: (f.positions.take a).map (·.1) ++ (f.positions.take k).map (·.2)
  sweep { b.inPool f.pool fun x => { x with
      attempts := (f.positions.drop a).map (·.1) ++ x.attempts, kits := (f.positions.drop k).map (·.2) ++ x.kits
      owed := x.owed ++ (if f.seeds = [] then f.owed else []) ++ [last] } with
    counts := { b.counts with spent := b.counts.spent.mapIdx fun kind c => c + spent.countP (·.kind = kind) }
    batches := b.batches.map fun s => { s with left := s.left - spent.countP (·.rid = s.rid) } } f.pool
def abandon : Board := b.run.elim b fun f => ends g { b with run := none } f none
/-- A new list on the message in work. -/
def resume : Move Next := match b.message, b.run with
  | some (i, μ), none => b.pools[i]?.elim (.error .Order, b) fun x =>
    let positions := (x.attempts.zip x.kits).take b.schedule.length.val; let c := positions.length
    match x.coins.head?.filter fun _ => b.schedule.least.val ≤ c with
    | none => (.ok .empty, b)
    | some coin =>
      let sealed := ((b.batchOf coin).bind (·.handed.coins[coin.index]?)).getD []
      let first := listDigest (bytes g.«name».val) x.S μ coin sealed
        (positions.map fun y => (attemptDigest y.1 ((b.kept y.1).elim [] (shownBytes ·.w)), y.2))
      (.ok (.list ((newest 255 x.owed).flatten ++ le 1 0 ++ le 1 c ++ coin.short ++ positions.flatMap fun y => y.1.short ++ y.2.short)),
        { b.inPool i fun x => { x with attempts := x.attempts.drop c, kits := x.kits.drop c, coins := x.coins.tail, owed := older 255 x.owed } with
          counts := { b.counts with lists := b.counts.lists + 1 }
          run := some { pool := i, coin, positions, first, owed := newest 255 x.owed, last := [(0, 0)] } })
  | _, _ => (.error .Order, b)
def begin (S : ℕ) (ctx M : Bytes) : Move Next := match b.poolOf S, b.run with
  | some i, none => if 255 < ctx.length then (.error .Order, b) else resume g { b with message := some (i, muOf g.group ctx M) }
  | _, _ => (.error .Order, b)

variable (f : Live)
/-- The lengths of an answer, and the coordinator's own value of the form. -/
def lens : ℕ → Lens
  | 0 => (0, keepers g.profile) | 2 => (1, 0) | 3 => (4, 1) | 4 => (6 * keepers g.profile, 2 * keepers g.profile) | _ => (0, 0)
def answerLen (kind : ℕ) : ℕ := if kind = 5 then 3680 else valLen (lens g kind)
def own (kind i : ℕ) : Vals := Option.getD (dflt := 0) do
  let x ← f.positions[i]?; let key := (← b.pools[f.pool]?).key; let k ← b.kept x.1; let w ← b.kit x.2
  match kind with
  | 2 => do let c ← f.picks[i]?; pure (fun _ => maskForm c.pick.c key k.u w.1, 0)
  | 3 => pure (openForm g.profile (← f.picks[i]?).pick.c key (← f.numbers[i]?) k.lu w.1 w.2)
  | 4 => pure (answerForm (← f.checks[i]?) w.1 w.2)
  | _ => pure 0
/-- The sums under Answer less the wraps, and the verdict that the commitments give. -/
def verdict (x : Item) (sum : Vals) : Except Abort (ℕ × Vals) :=
  let kid := bytes g.kid.val; let O := b.keepersOf g x; let k := b.kept x
  let κ : Vals := sum + (0, k.elim 0 (·.wraps.2) + (O.zipIdx.map fun a => drawK (wrapTape kid x a.1 fun c => sum.1 (6 * a.2 + c)) 0).sum)
  let Fit (v : ℕ) := ∀ a ∈ O.zipIdx, showing kid x a.1 v (κ.2 (2 * a.2 + v)) = chunk 32 (k.elim [] (·.shown)) (2 * a.2 + v)
  if Fit 1 then .ok (1, κ) else if Fit 0 then .ok (0, κ) else .error .Test
/-- What the answers have given so far: the next place, the list, the entries that pass replies on, and the verdicts. -/
structure Read where (place : ℕ) (live : Live) (out : Bytes) (tested : ℕ)
/-- The answers to one entry, which end the messages if it is the last one. -/
def readEntry (answers : List Bytes) (r : Read) (kind i : ℕ) (last : Prop) : Except Abort Read := do
  let f := r.live; let len := answerLen g kind; let parts := answers.map (piece · r.place len); let l := lens g kind
  need (∀ a ∈ answers, r.place + len ≤ a.length ∧ (last → a.length = r.place + len)) .Malformed
  let r := { r with place := r.place + len }
  if kind = 5 then
    let z ← orElse .Malformed (total parts fun a => (unpackQ 1280 a).map (cast (m := q)))
    pure { r with live := { f with response := residues 1280 z } }
  else
    let sum := b.own g f kind i + (← orElse .Malformed (total parts (readVals l)))
    match kind with
    | 0 => pure { r with live := { f with seeds := valBytes l sum }, out := r.out ++ entry 1 f.coin 0 (valBytes l sum) }
    | 2 => pure { r with live := { f with numbers := f.numbers ++ [(sum.1 0).val] } }
    | 3 => pure { r with live := { f with checks := f.checks ++ [sum] } }
    | _ => do
      let v ← b.verdict g ((f.positions[i]?.map (·.1)).getD f.coin) sum
      pure (if v.1 = 1 then { r with live := { f with pass := some v.2 }, tested := r.tested + 1 }
        else { r with out := r.out ++ entry 6 f.coin i (showBytes g.profile 0 v.2), tested := r.tested + 1 })
/-- All entries in order, up to the first refusal. -/
def read (answers : List Bytes) : Option Abort × Read :=
  if answers.length ≠ g.profile.t.val then (some .Order, ⟨0, f, [], 0⟩) else
  f.last.zipIdx.foldl (init := (none, ⟨0, f, [], 0⟩)) fun x e => if x.1 ≠ none then x else
    match b.readEntry g answers x.2 e.1.1 e.1.2 (e.2 + 1 = f.last.length) with
    | .ok r => (none, r)
    | .error why => (some why, x.2)
/-- The response of a pass, c s₁ of the rows, the covers and the messages for y. -/
def signatureOf (μ : Bytes) (κ : Vals) : Option (Option Bytes) := do
  let i := f.answered - 1; let x := (← f.positions[i]?).1; let c ← f.picks[i]?
  let covers ← total (b.keepersOf g x).zipIdx fun a => coverOf (bytes g.kid.val) x a.1 (fun k => κ.1 (6 * a.2 + k)) (κ.2 (2 * a.2 + 1))
  let z := cast f.response + scaledBy c.pick.c (← b.pools[f.pool]?).key.s₁ + covers + (← b.kept x).y
  pure (signature g.group μ (fun k => z k) c)
/-- The entries Respond, Answer and Open that the schedule asks for, and the number of Masks. Width 0 is the pipeline. -/
def asked (s : Schedule) : Live × ℕ :=
  let piped := if s.width.val = 0 then 1 else 0; let masked := f.picks.length
  let opens (n : ℕ) (f : Live) : Live := { f with last := f.last ++ (List.range' f.opened n).map (3, ·), opened := f.opened + n }
  if f.pass ≠ none then ({ f with last := [(5, f.answered - 1)] }, 0)
  else if f.answered < f.opened then (opens (piped * (masked - f.opened))
    { f with last := (4, f.answered) :: if s.early then [(5, f.answered)] else [], answered := f.answered + 1 }, piped)
  else if f.opened < masked then (opens (masked - f.opened) { f with last := [] }, piped)
  else ({ f with last := [] }, max s.width.val 1)
def toldFor (kind i : ℕ) : Bytes :=
  if kind = 3 then pack 49 [f.numbers[i]!] else if kind = 4 then valBytes (4, 1) (f.checks.getD i 0) else []
/-- The next message after the entries out, or the end of the list. -/
def next (μ out : Bytes) : Option (Move Next) :=
  match f.pass.filter fun _ => 0 < f.answered ∧ (5, f.answered - 1) ∈ f.last with
  | some κ => (b.signatureOf g f μ κ).map fun sig =>
    let b := ends g { b with counts := { b.counts with passed := b.counts.passed + 1 } } f (some κ)
    sig.elim (b.resume g) fun sig => (.ok (.signed sig), { b with message := none })
  | none => do
    let a := asked f b.schedule; let masked := f.picks.length
    let these := List.range' masked (min f.positions.length (masked + a.2) - masked)
    let picks ← these.mapM fun i => do
      pickAt g.group μ (bytes g.kid.val ++ f.coin.title ++ f.seeds) f.first i (← b.kept (← f.positions[i]?).1).w
    let b := { b with counts := { b.counts with masked := b.counts.masked + picks.reduceOption.length } }
    let f' := { a.1 with picks := f.picks ++ picks.reduceOption, last := a.1.last ++ these.map (2, ·) }
    pure (if (f.answered < f.positions.length ∨ f.pass ≠ none) ∧ none ∉ picks then
      (.ok (.step (out ++ f'.last.flatMap fun e => entry e.1 f.coin e.2 (toldFor f e.1 e.2))), { b with run := some f' })
      else (ends g b f none).resume g)
/-- The answers of all signers. At a refusal the list ends. -/
def round (answers : List Bytes) : Option (Move Next) := match b.run, b.message with
  | some f, some (_, μ) =>
    let r := b.read g f answers
    let b := { b with run := none, counts := { b.counts with tested := b.counts.tested + r.2.tested } }
    match r.1 with
    | some e => some (.error e, ends g b r.2.live none)
    | none => b.next g r.2.live μ r.2.out
  | _, _ => some (.error .Order, b)
end Board

end Refine.OutsideTables.Desk
