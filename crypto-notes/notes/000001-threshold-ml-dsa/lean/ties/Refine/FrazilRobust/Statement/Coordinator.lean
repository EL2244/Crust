import Refine.FrazilRobust.Statement.Office
/-! # The calls of the coordinator

A round and the calls of the caller in section 8 of specs/frazil-robust.md. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open frazil_robust.coordinator (Coordinator Choice)
open frazil.coordinator (Schedule)
open seed_engine.firm.claims (Roster)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

/-- An answer: its sender, the number of its letter and its bytes. -/
abbrev Reply := ℕ × ℕ × Bytes
def replyIn (a : coordinator.Answer) : Reply := (a.«from».val, a.number.val, bytes a.bytes.val)
def Scheduled (s : Schedule) : Prop := 0 < s.width.val ∧ s.width.val ≤ 16 ∧ s.ahead.val ≤ 16 ∧ 0 < s.least.val ∧ s.least.val ≤ s.length.val ∧ s.length.val ≤ 16
def Chooses (g : Group) (c : Choice) : Prop := c.preparers.val ||| c.signers.val < 2 ^ g.profile.n.val ∧ 0 < c.audited.val ∧ c.audited.val ≤ 8

namespace Office
variable (g : Group) (t : Terms) (B : Board) (R : Roster) (O : Office)
/-- The parts of the first answer of j under the last number, or one empty part if it is malformed. The answer to a step ahead of another part is empty. -/
def partsFrom (l : List Reply) (j : ℕ) : Option (List Bytes) := (l.find? fun a => a.1 = j ∧ a.2.1 = O.number).map fun a =>
  ((splitUp O.counted[j]! a.2.2).filter fun x => ¬ (O.beside = none ∧ 1 < x.length ∧ x[0]! ≠ [])).getD [[]]
/-- The answers for the job in work. Those to a list beside it wait there, and parts with no answer ride again if a letter got none. -/
def gather (l : List Reply) : Office × Got :=
  let of (f : List Bytes → Bytes) : Got := (List.range g.profile.n.val).map fun j => if O.asked.testBit j then (O.partsFrom l j).map f else none
  let Lost (j : ℕ) := O.asked.testBit j ∧ O.partsFrom l j = none
  let N := { O with owed := O.owed.mapIdx fun j x => if Lost j then O.riding[j]! ++ x else x, riding := O.riding.mapIdx fun j x => if Lost j then [] else x }
  match O.beside with
  | none => (N, of List.getLast!)
  | some x => ({ N with beside := some (x.1, (of List.getLast!).map (·.filter (· ≠ []))) }, of List.head!)
/-- The counts and the preparers of a batch, with the kits and coins that its attempts are expected to use. -/
def order (attempts : ℕ) (short : Bool) : Except Abort (items.Order × ℕ) := do
  let U := O.choice.preparers.val &&& O.active g; let p := g.profile; let s := O.schedule; let size := O.choice.audited.val
  need (¬ O.Busy ∧ p.t.val ≤ card U ∧ size < attempts ∧ attempts ≤ 128 ∧ ∀ j ∈ rising U, O.batches.countP (crew ·.1.source |>.testBit j) < 64) .Order
  let κ := card U - 2 * p.f.val; let free (kind : ℕ) := (O.usable kind (O.pick g U)).length
  let used := attempts - size + free 0 + 1 - s.least.val
  let kits := min (ceilDiv (ceilDiv (used * 5 * (s.width.val + s.ahead.val)) 8 + s.least.val - free 1) κ * κ) (512 / κ * κ)
  pure (⟨word attempts, word kits, word (min (max (ceilDiv (used * 5) 8) 1 - free 2) 128), short, salted (zeros 32)⟩, U)
def prepare (attempts : ℕ) (short : Bool) : Except Abort (Office × Said) :=
  (fun x => ({ O with signing := false }.oweAbandon x.2).send (.salts x.1 x.2) x.2 0 [[]]) <$> O.order g attempts short
def resume : Except Abort (Office × Said) := (fun _ => { O with signing := true }.next g) <$> need (¬ O.Busy ∧ (O.task.isSome ∨ O.docket ≠ [])) .Order
def discard : Office := let none' := List.replicate g.profile.n.val []
  { O with work := .none, task := none, batches := [], docket := [], beside := none, free := [[], [], []], owed := none', riding := none', again := none' }
/-- The items that are free or named by a list in work. -/
def live : List Course := (match O.work with | .list c => [c] | _ => []) ++ O.beside.toList.map (·.1)
def items (kind : ℕ) : List Ident := O.free[kind]! ++ O.live.flatMap fun c => [c.positions.map (·.1), c.positions.map (·.2), [c.coin]][kind]!

variable [X : Ext]
/-- The job in work takes its answers. -/
def go (w : Work) (got : Got) : Turns := match w with
  | .none => pure (O, .empty)
  | .salts o U => O.request g t o U got
  | .batch y => do
    let x ← ask ((watches g R (Script.set (O.unnamed g)) (got.map (·.map bytesOf))).run y)
    O.follow g t x.2 (← rich x.1.toOption)
  | .list c => rich (O.step g c got)
  | .lanes c z => O.summed g t c z got
  | .places c b => pure (O.placed g t c b got)
  | .dispute c x => O.sketched g t R c x got
  | .signs c x j l ring u v => pure (O.signedBy g B c x j l ring u v got)
  | .pair c x ring claims request => O.paired g t c x ring claims request got
  | .trial I none _ e => O.proved g t R I e got
  | .trial I (some a) b e => O.answered g t I a b e got
  | .exhibit x => O.sealed g t B x got
end Office
/-- **A round.** If more than f holders would be named it stops with Test, unless this round gives the signature. -/
def rounds [X : Ext] (g : Group) (t : Terms) (B : Board) (R : Roster) (l : List Reply) : Acts Office Said := do
  let O ← get
  inside (test (O.work ≠ .none) .Order)
  let x := O.gather g l
  let y ← inside ({ x.1 with work := .none }.go g t B R O.work x.2)
  if y.1.broken ∧ ¬ ∃ σ n u, y.2 = .signed σ n u then
    becomes { y.1 with work := .none }
    throw .Test
  else
    becomes y.1
    pure y.2

/-! ## Lengths, ranges and room -/
def FitSumming (g : Group) (z : Summing) (U : ℕ) : Prop := z.v.length = 32 ∧ z.sums.length = g.profile.n.val ∧ z.blame.any < 2 ^ g.profile.n.val ∧
  (z.places = [] ∨ z.places.length = g.profile.n.val ∧ ∀ j ∈ rising U, Bounded 1280 q z.places[j]!)
def FitFeud (c : Course) (x : Feud) : Prop := x.height = c.opened ∧ x.d.length = 64 ∧ x.dl.length = 64
def FitExhibit (x : coordinator.trial.Exhibit) : Prop := x.head.val ≠ [] ∧ x.head.val.length < 2 ^ 32 ∧ x.rings.val.length ≤ 6 ∧ ∀ r ∈ x.rings.val, r ∈ SeedEngineFirm.accountRings
/-- What each job reads. U are the holders that were asked, and a list stands beside the first (Z1) only. -/
def FitWork (g : Group) (t : Terms) (U : ℕ) (beside : Prop) : Work → Prop
  | .none => ¬ beside
  | .salts _ V => V = U ∧ ¬ beside
  | .batch w => FitWatch g w ∧ w.terms = t ∧ ¬ beside
  | .list c => Waits g c ∧ c.tale.signers = U ∧ c.cut = 0 ∧ ¬ beside
  | .lanes c z => HasPassed g c ∧ FitSumming g z U ∧ U &&& c.tale.signers = U ∧ (∀ s ∈ z.sums, s = []) ∧ (beside → z.places = [])
  | .places c b => HasPassed g c ∧ U &&& c.tale.signers = U ∧ b.any < 2 ^ g.profile.n.val ∧ ¬ beside
  | .dispute c x => Ended g c ∧ FitFeud c x ∧ ¬ beside
  | .signs c x j l ring u v => Ended g c ∧ FitFeud c x ∧ j < l ∧ l < g.profile.n.val ∧ ring < 2 ∧ u.length ≤ 37 ∧ v.length ≤ 37 ∧ ¬ beside
  | .pair c x ring claims request => Ended g c ∧ FitFeud c x ∧ ring < 2 ∧ request.length < 2 ^ 16 ∧ ¬ beside ∧
      ∃ a b, claims = [a, b] ∧ a.by' < b.by' ∧ b.by' < g.profile.n.val ∧ a.bytes.length + b.bytes.length < 2 ^ 16
  | .trial I a b e => ¬ beside ∧ I.provers.val < 2 ^ g.profile.n.val ∧ b.any < 2 ^ g.profile.n.val ∧ I.case.val.length + I.beside.val.length < 2 ^ 25 ∧
      (∀ l ∈ a, (l.map (·.j.val)).Sublist (rising I.provers.val) ∧ ∀ x ∈ l, 4627 ≤ x.tail.val.length ∧ x.tail.val.length < 2 ^ 24 ∧
        x.rings.val ≠ [] ∧ x.rings.val.Sublist SeedEngineFirm.accountRings) ∧
      match e with
      | .batch s last => IsSource g s ∧ last.length = 64
      | .lanes c z => HasPassed g c ∧ FitSumming g z I.provers.val ∧ I.provers.val &&& c.tale.signers = I.provers.val ∧
          ∀ j ∈ rising I.provers.val, z.sums[j]!.length = lanes g.profile ∧ ¬ c.torn.testBit j
      | .dispute c => Ended g c
  | .exhibit x => FitExhibit x ∧ ¬ beside
/-- A batch counts its items that are free or listed. A stop drops the job in work, so that items may be lost then. -/
structure FitOffice (g : Group) (t : Terms) (B : Board) (O : Office) : Prop where
  fixed : FirmGroup g ∧ Valid t ∧ Serves t g.profile ∧ B.keys.length = g.profile.n.val ∧ Scheduled O.schedule ∧ Chooses g O.choice
  holders : ∀ n ∈ [O.stays.length, O.owed.length, O.counted.length, O.riding.length, O.again.length], n = g.profile.n.val
  queue : O.named ||| O.asked < 2 ^ g.profile.n.val ∧ O.late.Nodup ∧ (∀ j ∈ O.late, j < g.profile.n.val) ∧ O.score.spent.length = 3 ∧
    (∀ j ∈ O.late, ¬ O.named.testBit j) ∧ card O.named + O.late.length ≤ g.profile.f.val
  parts : (∀ l ∈ O.owed ++ O.riding ++ O.again, ∀ x ∈ l, x.1 < 128) ∧ (O.work ≠ .none → ∀ j ∈ rising O.asked, 0 < O.counted[j]! ∧ O.counted[j]! ≤ 256)
  stock : O.free.length = 3 ∧ (O.batches.map fun b => b.1.digest).Nodup ∧ (∀ a ∈ O.batches, ∀ b ∈ O.batches, a.1.source.rid = b.1.source.rid → a.1.source = b.1.source) ∧
    ∀ b ∈ O.batches, FitStored g b.1 ∧ b.2.2 &&& crew b.1.source = b.2.2 ∧
      let n := ((List.range 3).flatMap O.items).countP (·.1 = bytes b.1.digest.val); n ≤ b.2.1 ∧ (¬ O.broken → n = b.2.1)
  items : (∀ kind < 3, (O.items kind).Nodup) ∧ (∀ x ∈ O.items 0, (O.kept x).isSome) ∧
    (∀ x ∈ O.items 1, ∃ b ∈ O.stored x, x.2 < b.1.source.order.kits.val) ∧ ∀ x ∈ O.items 2, ∃ b ∈ O.stored x, x.2 < b.1.source.order.coins.val
  work : (FitWork g t O.asked O.beside.isSome O.work ∨ O.broken ∧ O.work = .none) ∧ (∀ x ∈ O.beside, Waits g x.1 ∧ x.1.tale.steps = [] ∧ x.1.cut = 0) ∧
    (∀ x ∈ O.docket, FitExhibit x) ∧ (∀ μ ∈ O.task, μ.length = 64) ∧
    ∀ o U, O.work = .salts o U → O.choice.audited.val < o.attempts.val ∧ o.attempts.val ≤ 128
/-- All counts lie under 2^60, and the bytes and parts that wait to be sent, may ride again or stand in calls for certificates, with the numbers of collected certificates, batches and free items, total under 2^40. -/
def Room (O : Office) : Prop := let s := O.score
  (∀ c ∈ [O.drawn, O.number, s.lists, s.masked, s.bodies, s.tested, s.passed, s.refused, s.disputes, s.trials, s.events, s.lost] ++ s.spent ++ O.stays,
    c < 2 ^ 60) ∧ (((O.owed ++ O.riding ++ O.again).flatten.map (·.2.length + 1)).sum + (O.docket.map fun x => x.body.val.length + x.head.val.length + 1).sum +
    O.certificates.length + O.batches.length + O.free.flatten.length < 2 ^ 40)

/-! ## Claims -/
variable [X : Ext]
/-- The code holds the state N, which fits, and keeps its roster. -/
def Holds' (g : Group) (t : Terms) (B : Board) (C C' : Coordinator) (N : Office) : Prop := IsOffice g t B C' N ∧ FitOffice g t B N ∧ C'.roster = C.roster
/-- A call that gives a turn, or refuses and changes nothing. -/
def Turned' (g : Group) (t : Terms) (B : Board) (C : Coordinator) (x : Except Abort (Office × Said)) (r : Res coordinator.Turn) (C' : Coordinator) : Prop :=
  match r, x with
  | .Ok u, .ok y => said u = y.2 ∧ Holds' g t B C C' y.1
  | .Err e, .error e' => e = e' ∧ C' = C
  | _, _ => False

/-- **A new coordinator** refuses holders or a schedule that do not fit. -/
def Opens' : Prop := ∀ aes, Sound aes → ∀ (g : Group) t H s (fresh : Array U8 32#usize), Few H.claims.val → Valid t → GroupOn (fun _ => True) g →
  Coordinator.new (g, t) H s fresh ⦃ r => if Seated g t H ∧ Scheduled s then let n := g.profile.n.val; let none' := List.replicate n []
      ∃ C, r = .Ok C ∧ let O : Office := ⟨s, bytes fresh.val, 0, false, 0, [], .replicate n 0, [], [[], [], []], none', 0, 0, .replicate n 0, 0, .none, none, none,
        false, [], none', none', ⟨Script.set (everyone g.profile), Script.set (everyone g.profile), 1#usize, false⟩, [], ⟨0, 0, 0, 0, 0, 0, [0, 0, 0], 0, 0, 0, 0⟩⟩
      IsOffice g t (boardOf g H) C O ∧ FitOffice g t (boardOf g H) O
    else r = .Err .Order ⦄

/-- **round returns on all answers** where the steps return. -/
def Rounds : Prop := ∀ aes, Sound aes → ∀ g t B C O (l : Slice coordinator.Answer), IsOffice g t B C O → FitOffice g t B O → Room O →
  (l.val.map (·.bytes.val.length + 1)).sum < 2 ^ 40 →
  Does (said · = ·) (Holds' g t B C) (Coordinator.round C l) (rounds g t B C.roster (l.val.map replyIn)) O

/-- **The calls that start work, and rest.** -/
def Starts' : Prop := ∀ aes, Sound aes → ∀ g t B C O, IsOffice g t B C O → FitOffice g t B O → Room O →
  (∀ (n : Usize) short, Coordinator.order C n short ⦃ r => Matches (fun a y => (a.1, a.2.val) = y) r (O.order g n.val short) ⦄ ∧
    Coordinator.prepare C n short ⦃ r C' => Turned' g t B C (O.prepare g n.val short) r C' ⦄) ∧
  Coordinator.resume C ⦃ r C' => Turned' g t B C (O.resume g) r C' ⦄ ∧
  (∀ ctx M : Slice U8, Coordinator.begin C ctx M ⦃ r C' => Turned' g t B C (do
    need (ctx.val.length ≤ 255) .Malformed
    { O with task := some (Mldsa.read (Fips204.Keccak.shake256 (bytes g.tr.val ++ (le 1 0 ++ le 1 ctx.val.length ++ bytes ctx.val ++ bytes M.val))) 0 64) }.resume g)
    r C' ⦄) ∧
  Coordinator.rest C ⦃ r C' => lettersIn r = (O.rest g).2 ∧ Holds' g t B C C' (O.rest g).1 ⦄

/-- **The choices of the caller, names from certificates, new links, and what the coordinator tells.** A new link changes nothing before the first
letter for its holder, as written records it. No claim shows that written holds each preparer of items in stock or each holder asked in open work. -/
def Tells : Prop := ∀ aes, Sound aes → ∀ g t B C O, IsOffice g t B C O → FitOffice g t B O → Room O → let Is := Holds' g t B C
  (∀ s, Coordinator.reschedule C s ⦃ r C' => if Scheduled s then r = .Ok () ∧ Is C' { O with schedule := s } else r = .Err .Order ∧ C' = C ⦄) ∧
  (∀ c, Coordinator.choose C c ⦃ r C' => if ¬ O.Busy ∧ Chooses g c then r = .Ok () ∧ Is C' { O with choice := c } else r = .Err .Order ∧ C' = C ⦄) ∧
  (∀ (b : Slice U8) x, namedIn g t B (bytes b.val) = some x → Coordinator.name C b ⦃ r C' => if O.Busy then r = .Err .Order ∧ C' = C else match x with
    | .error e => r = .Err e ∧ C' = C
    | .ok U => let N := O.settle g ⟨U, 0⟩; Is C' N ∧ if N.broken then r = .Err .Test else ∃ V, r = .Ok V ∧ V.val = U ⦄) ∧
  Coordinator.discard C ⦃ C' => Is C' (O.discard g) ⦄ ∧
  Coordinator.impl.certificates C ⦃ r C' => r.val.map (fun x => (x.1.val, bytes x.2.val)) = O.certificates ∧ Is C' { O with certificates := [] } ⦄ ∧
  Coordinator.active C ⦃ r => r.val = O.active g ⦄ ∧ Coordinator.impl.named C ⦃ r => r.val = O.named ⦄ ∧ Coordinator.stopped C ⦃ r => r = O.broken ⦄ ∧
  Coordinator.impl.free C ⦃ r => nats r.val = O.free.map List.length ⦄ ∧ Coordinator.impl.choice C ⦃ r => r = O.choice ⦄ ∧
  Coordinator.impl.counts C ⦃ r => scoreIn r = O.score ⦄ ∧
  ∀ j : Usize, Coordinator.relink C j ⦃ r C' => if j.val < t.n.val ∧ ¬ O.written.testBit j.val then r = .Ok () ∧ C' = C else
    if ¬ O.Busy ∧ j.val < t.n.val then r = .Ok () ∧ Is C' (O.settle g ⟨0, 2 ^ j.val⟩) else r = .Err .Order ∧ C' = C ⦄

end Refine.FrazilRobust
