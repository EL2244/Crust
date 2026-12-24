-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.Plan`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpHooks
import MoulinHelped.Adaptive.Static.Proof.FlowMove
import MoulinHelped.Adaptive.Static.Proof.Simulation.Flow
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

inductive MoveOutcome (x : Move G)
  | said (r : x.Reply) (w : World G) | pass (w : World G) (a : PrepRun G) (κ : PrepResult G) (f : Response G → x.Reply)
  | late (y : OnlineMove G) (f : y.Reply → x.Reply)
variable (w : World G)
def World.land (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) : PreCommit G (PrepResult G) → MoveOutcome (.reply c r p)
  | .send s k => .said (.sent (s.body (w.own a))) (w.flown c a s k)
  | .done κ => .pass { w with runs := w.runs.set c { a with result := some κ } } { a with result := some κ } κ id
  | _ => .said .quiet { w with runs := w.runs.set c a }
def World.draw (d : Transcript G) : PMF (World G) := match d.sid with
  | some I => if (w.tables.lookup I).isSome then pure w else (unif _).map fun T => { w with tables := (I, T) :: w.tables }
  | none => pure w
def World.ahead (tk : Task G → Party G → Bool) : (x : Move G) → PMF (MoveOutcome x)
  | .online y => pure (.late y id)
  | .look => pure (.said (w.tags, w.runs.length) w)
  | .start j t => pure (if w.Starts j t (tk t j) then .said (.sent {}) (w.begun Task.plan j t) else .said .quiet w)
  | .abort c => pure (match w.runs[c]? with
    | none => .said .quiet w
    | some a => .said (if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then
        .disclosed (w.own a).streams a.own.2 else .quiet) { w with runs := w.runs.set c { a with wait := none } })
  | .reply c r p => match w.runs[c]?, w.hears c r p with
    | some a, some (.inr k) => do
      let w₁ ← w.draw ⟨a.transcript.task, r :: a.transcript.past⟩
      let v ← if Draws a then nth <$> each 64 fun _ => dither a.transcript.task.roundingRow else pure a.own.2
      pure (w₁.land c r p (heard a r p v) k)
    | some a, some (.inl x) => pure (.said x { w with runs := w.runs.set c { a with wait := none } })
    | _, _ => pure (.said .quiet w)
def MoveOutcome.put {x : Move G} (p : List (SessionId G × (Party G → OutputShares))) : MoveOutcome x → MoveOutcome x
  | said r w => said r { w with committed := p } | pass w a κ f => pass { w with committed := p } a κ f | y => y
structure Mode.Plain {U : Above G} (μ : Mode G (Laws U)) : Prop where
  table : ∀ w, μ.table w = U.pick (unif _)
  dith : ∀ w a, μ.dither w a = U.pick (nth <$> each 64 fun _ => Moulin.Proof.dither a.transcript.task.roundingRow)
  takes : ∀ t j s, μ.takes t j s = pure (U.takes t j s, s)
  enter : μ.enter = U.enter
  after : μ.online = U.after
def World.with (I : SessionId G) (v : Party G → OutputShares) : World G := { w with committed := w.committed ++ [(I, v)] }
def MoveOutcome.rest {U : Above G} (μ : Mode G (Laws U)) (s : U.σ) {x : Move G} : MoveOutcome x → PMF (x.Reply × World G × U.σ)
  | said r w' => pure (r, w', s)
  | late y f => (U.after y s).map fun r => (f r.1, w, r.2)
  | pass w' a κ f => a.transcript.sid.elim (pure (f .quiet, w', s)) fun I =>
    (if (w'.committed.lookup I).isSome then pure (w', s) else (μ.firstCommit w' a κ s).map fun r => (w'.with I r.1, r.2)).bind fun z =>
      (U.enter (z.1.entryAt I a κ) z.2).map fun r => (f r.1, z.1, r.2)
def Parts : Prop := ∀ G : Setup, (∀ (U : Above G) (μ : Mode G (Laws U)) x w s, μ.Plain →
    step Task.plan μ x (w, s) = (w.ahead (U.takes · · s) x).bind (MoveOutcome.rest w μ s)) ∧
  ∀ (w : World G) tk x p, World.ahead { w with committed := p } tk x = (w.ahead tk x).map (MoveOutcome.put p)

structure Due (G : Setup) where (base : Transcript G) (told : ℕ → Option (ℕ → Moulin.Fp)) (raw : Party G → OutputShares) (key : Party G → Vals)
def fill (t : Task G) (j : Party G) (key : Vals) (out : OutputShares) : OutputShares := match t with
  | .keygen _ => out
  | .batch .. => update out .key (cut (2944, 1280) key)
  | .reshare S .. => fun x => match x, decide (j ∈ S) with
    | .key, true => key | .pad, true => cut (5912, 2608) (out .pad - out .part)
    | .keyMask, false => cut (5912, 2608) (out .keyMask) | .tagTest, false => skip (5912, 2608) (out .keyMask) | .pad, false => out .pad | _, _ => 0
def World.of (no : ℕ) : ℕ := (w.committed.take no).countP (·.1.1 matches .keygen _)
def World.crowds (ds : List (Due G)) : List (Crowd G) := ds.mapIdx fun no D =>
  ⟨no, w.of no, D.base.afterCommit, D.told, fun j => fill D.base.afterCommit.task j (D.key j) (D.raw j + w.committed[no]?.elim 0 (·.2 j))⟩
def World.due (a : PrepRun G) (κ : PrepResult G) (s : State G) : Due G :=
  ⟨a.transcript.upto (a.transcript.past.length - 1), κ.revealed, fun j => (w.peerRun a.transcript j).elim 0 fun b =>
    κ.out j (w.own b) + Pi.single .pad (padOver j (a.transcript.task.padSet j) (w.own b).streams .online), fun j => (s.share a.transcript.task j).getD 0⟩
structure World.Pays (D : Due G) : Prop where
  ok : D.base.task.Ok
  long : 1 ≤ D.base.past.length ∧ (D.base.task.receivers = ∅ → 4 ≤ D.base.past.length)
  told : ∀ τ, (D.told τ).isSome → τ < D.base.task.attempts
  seats : ∀ j ∈ (D.base.task.parties ∪ D.base.task.receivers) \ G.corrupt, ∃ b ∈ w.peerRun D.base j, b.Locked ∧ b.log.length = D.base.past.length + 1 ∧
    b.transcript.upto D.base.past.length = D.base ∧ ∃ κ : PrepResult G, κ.revealed = D.told ∧
      κ.out j (w.own b) + Pi.single .pad (padOver j (D.base.task.padSet j) (w.own b).streams .online) = D.raw j ∧
      ∀ r l k s, (steps Task.plan b).after D.base.gots = .send s k →
        k r l = if j ∈ D.base.task.holders ∪ D.base.task.receivers then .done κ else .fail
  packed : D.base.task.slots ≠ 0 → D.base.past.length = 17
def World.Owes (ds : List (Due G)) : Prop :=
  List.Forall₂ (fun (D : Due G) (y : SessionId G × (Party G → OutputShares)) => D.base.sid = some y.1 ∧ w.Pays D) ds w.committed
def World.Entered (d : Transcript G) (j : Party G) : Prop := ∃ b ∈ w.peerRun d j, b.result.isSome
def World.Parted (d : Transcript G) (i j : Party G) : Prop := ∃ b ∈ w.peerRun d i, w.KeysDiffer b j
structure World.Goes (tk : Task G → Party G → Bool) (w' : World G) : Prop where
  passed : w'.committed = w.committed
  pays : ∀ D, w.Pays D → w'.Pays D
  entered : ∀ d j, w.Entered d j → w'.Entered d j
  parted : ∀ d i j, w.Parted d i j → w'.Parted d i j
  runs : ∀ b ∈ w'.runs, tk b.transcript.task b.party ∨ ∃ a ∈ w.runs, a.party = b.party ∧ a.transcript.task = b.transcript.task
def World.keyed : ℕ := w.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task matches .keygen _ ∧ a.result.isSome
structure World.Passing (tk : Task G → Party G → Bool) (w' : World G) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) : Prop where
  grows : w.Goes tk w'
  run : a ∈ w'.runs ∧ a.result = some κ ∧ a.transcript.sid = some I
  fresh : ¬ w.Entered a.transcript a.party ∧ ∀ d j, w'.Entered d j → w.Entered d j ∨ d.sid = some I ∧ j = a.party
  sane : if (w.committed.lookup I).isSome then w'.Sane Task.plan else ∀ v, (w'.with I v).Sane Task.plan
  keyed : w'.keyed = w.keyed + if a.transcript.task.IsLeader a.party ∧ a.transcript.task matches .keygen _ then 1 else 0
def Fronts : Prop := ∀ (G : Setup) (w : World G) tk x, G.Ok → w.Sane Task.plan → w.keyed ≤ G.maxKeys ∧ ∀ y ∈ (w.ahead tk x).support, match y with
  | .said _ w' => w'.Sane Task.plan ∧ w.Goes tk w' ∧ w'.keyed = w.keyed ∧ ∀ d j, w'.Entered d j → w.Entered d j
  | .pass w' a κ _ => ∃ I, w.Passing tk w' a κ I
  | .late .. => True
def Firsts : Prop := ∀ (G : Setup) (w : World G) ds a κ I s, G.Ok → (∀ v, (w.with I v).Sane Task.plan) → w.Owes ds → a ∈ w.runs →
  a.result = some κ → a.transcript.sid = some I → let D := w.due a κ s; let t := a.transcript.task
  (∀ v, (w.with I v).Owes (ds ++ [D])) ∧ w.committed.length < G.maxRuns ∧ (∃ n ∈ w.index a.transcript, n < G.maxRuns) ∧
  w.committed.countP (·.1.1.cap.1 = t.cap.1) < t.cap.2 ∧ (∀ j, D.raw j .wideMask = 0 ∧ (t.receivers = ∅ → D.raw j .part = 0)) ∧
  D.base.afterCommit.sid ∉ ds.map (·.base.afterCommit.sid) ∧
  (w.Sound Task.plan a.transcript → t.receivers = ∅ → ∃ c : ℕ → OutputShares, ∀ j ∈ t.holders \ G.corrupt, ∀ x ≠ .pad, D.raw j x = curve t.f (c · x) (G.point j))
def Enters : Prop := ∀ (G : Setup) (w : World G) ds a κ I, G.Ok → w.Sane Task.plan → w.Owes ds → a ∈ w.runs →
  a.result = some κ → a.transcript.sid = some I → ∃ (no : ℕ) (D : Due G) (v : Party G → OutputShares), ds[no]? = some D ∧ w.committed[no]? = some (I, v) ∧
    w.entryAt I a κ = ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v a.party⟩ ∧
    a.transcript.past.length = D.base.past.length + 1 ∧ a.transcript.upto D.base.past.length = D.base ∧
    a.party ∈ (a.transcript.task.holders ∪ a.transcript.task.receivers) \ G.corrupt ∧ (a.transcript.task.receivers ≠ ∅ → ∀ j ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt, j ≠ a.party →
      ¬ w.Parted D.base a.party j ∧ ¬ w.Parted D.base j a.party)

variable (g : Oracles) (s : State G) (C : Crowd G)
def State.Tagged (j : Party G) (d : Transcript G) : Prop := ∃ τ ∈ s.tags, τ.1 = j ∧ τ.2.1 = d
def Crowd.Wave (d : Transcript G) : Prop := C.t matches .batch .. ∧ 3 ≤ C.at d
def Crowd.Short (d : Transcript G) : Prop := C.Wave d ∧ (C.rep d 3).fast = true
def Crowd.Tries (d : Transcript G) : Prop := C.Wave d → C.ts d ≠ [] ∧ (C.ts d).Pairwise (· < ·) ∧ ∀ τ ∈ C.ts d, C.told τ ≠ none
structure State.Reached (i : Party G) (d : Transcript G) : Prop where
  under : C.Under d
  seat : i ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt
  tries : C.Tries d
  vouched : ∀ n < C.at d, ∀ j ∈ C.echo n \ G.corrupt, s.Tagged j (d.upto (C.len + n))
  rows : ∀ k ∈ Icc 2 5, ¬ C.t matches .batch .. → C.lag k < C.at d → i ∈ C.t.testers ∧
    ∃ c, ∀ j ∈ C.t.testers \ G.corrupt, C.entry d k (C.E j) = curve (C.t.degree true) c (G.point j)
  long : ¬ C.Short d
def Crowd.Had (a : OnlineRun G) (d : Transcript G) : Prop :=
  d.past.length ≤ a.transcript.past.length ∧ d = a.transcript.upto d.past.length ∧ (C.Wave a.transcript → C.Wave d)
def Crowd.Past (a : OnlineRun G) : Prop := C.Wave a.transcript ∨ ∃ p, a.result = some (some p)
def Crowd.owns (a : OnlineRun G) : OutputShares := if C.Past a then update (C.E a.party) .part (C.term g a.party) else C.E a.party
structure State.Fine (a : OnlineRun G) : Prop where
  under : C.Under a.transcript ∧ a.party ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt ∧ C.Tries a.transcript
  own : ∃ u, a.own.2 = C.owns g a + Pi.single .wideMask u
  wait : ∀ k ∈ a.wait, s.Reached C a.party a.transcript ∧ ∃ f, (C.flow g a.party a.transcript).head g = .send f k ∧
    a.log.head? = some (f, f.body a.own.2) ∧ (a.party ∈ f.echo → s.Tagged a.party a.transcript)
  kept : ∀ p, a.result = some (some p) → s.Reached C a.party a.transcript ∧ C.at a.transcript = 2 ∧ a.wait = none ∧ ∃ S key K, C.t = .batch S key K ∧
    p.key = key ∧ p.A = (C.pool g key).A ∧ p.maskedKey = (C.pool g key).maskedKey ∧ (∀ τ, p.image τ = none ∨ p.image τ = (C.pool g key).image τ) ∧
    ∀ b ∈ s.runs, b.party = a.party → b.own.1 = a.own.1 → C.Wave b.transcript → ∀ τ ∈ C.ts b.transcript, p.image τ = none
  spent : ∀ S key K, C.t = .batch S key K → C.Wave a.transcript →
    (key.keyNo, a.transcript.upto (C.len + 3), C.msg a.transcript, C.mu g a.transcript key) ∈ s.sessions
  born : C.Wave a.transcript → ∃ b ∈ s.runs, b.party = a.party ∧ b.own.1 = a.own.1 ∧ ∃ p, b.result = some (some p)
def spends (cs : List (Crowd G)) (a : OnlineRun G) : ℕ :=
  cs[a.own.1]?.elim 0 fun C => if C.t.IsSpender a.party ∧ C.Wave a.transcript then (C.ts a.transcript).length else 0
structure State.Tidy (cs : List (Crowd G)) : Prop where
  crowds : (cs.map (·.base.sid)).Nodup ∧ ∀ (n : ℕ) (C : Crowd G), cs[n]? = some C → C.no = n ∧ C.t.Ok ∧ 1 ≤ C.base.past.length ∧
    (C.t.receivers = ∅ → 4 ≤ C.base.past.length) ∧ ∀ τ, (C.told τ).isSome → τ < C.t.attempts
  runs : ∀ a ∈ s.runs, ∃ C ∈ cs[a.own.1]?, s.Fine g C a
  apart : s.runs.Pairwise fun a b => a.party = b.party → a.own.1 = b.own.1 → ∀ C ∈ cs[a.own.1]?,
    (C.Wave a.transcript ∨ C.Wave b.transcript) ∧ (C.Wave a.transcript → C.Wave b.transcript → (C.ts a.transcript).Disjoint (C.ts b.transcript))
  tags : ∀ τ ∈ s.tags, ∃ a ∈ s.runs, ∃ C ∈ cs[a.own.1]?, a.party = τ.1 ∧ C.Had a τ.2.1 ∧ s.Reached C τ.1 τ.2.1 ∧
    (∃ f k, (C.flow g τ.1 τ.2.1).head g = .send f k ∧ τ.1 ∈ f.echo ∧ τ.2.2 = (f.body (C.E τ.1)).entry) ∧
    ∀ key share, .store key share ∈ (C.flow g τ.1 τ.2.1).asks g → (τ.1, key, share (C.E τ.1)) ∈ s.stored
  recs : ∀ x ∈ s.stored, ∃ a ∈ s.runs, ∃ C ∈ cs[a.own.1]?, ∃ d share, a.party = x.1 ∧ C.Had a d ∧ s.Reached C x.1 d ∧
    .store x.2.1 share ∈ (C.flow g x.1 d).asks g ∧ x.2.2 = share (C.E x.1)
  reports : ∀ x ∈ s.reports, ∃ C ∈ cs, ∃ d, s.Reached C x.1 d ∧ .report x.2 ∈ (C.flow g x.1 d).asks g
  met : (s.runs.map (spends cs)).sum ≤ s.attemptsSpent ∧ s.attemptsSpent ≤ G.maxAttempts
def State.Marked (j : Party G) (d : Transcript G) : Prop := (j, d) ∈ s.fast.marks.map (·.1)
def Crowd.Forms (j : Party G) (d : Transcript G) (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) : Prop := C.Short d ∧
  ∃ S key K, C.t = .batch S key K ∧ (C.brief g j d key).head g = .send (C.briefSent g j d key) k
structure State.Shorts (cs : List (Crowd G)) : Prop where
  runs : ∀ a ∈ s.runs, ∀ C ∈ cs[a.own.1]?, C.Short a.transcript → a.wait = none ∧ a.result = none ∧ a.party ∈ C.t.signers ∧
    ∀ n ∈ Icc 3 5, n < C.at a.transcript → s.Marked a.party (a.transcript.upto (C.len + n))
  waits : ∀ c k, (c, k) ∈ s.fast.waits → ∃ a ∈ s.runs[c]?, ∃ C ∈ cs[a.own.1]?, C.Forms g a.party a.transcript k ∧
    (C.at a.transcript < 6 → s.Marked a.party a.transcript)
  once : (s.fast.marks.map (·.1)).Nodup
  marks : ∀ j d, s.Marked j d → ∃ a ∈ s.runs, ∃ C ∈ cs[a.own.1]?, a.party = j ∧ C.Had a d ∧ ∃ k, C.Forms g j d k
def Truth : Prop := ∀ (G : Setup) g (s : State G) cs, G.Ok → s.Tidy g cs → ∀ a ∈ s.runs, ∀ C ∈ cs[a.own.1]?,
  (∀ r p P, a.take s.tags (fun _ => False) r p = some (.inr P) → let d : Transcript G := ⟨a.transcript.task, r :: a.transcript.past⟩
    P = .fail ∨ P = C.flow g a.party d ∧ s.Reached C a.party d) ∧
  ∀ pool ts msg, a.result = some (some pool) → ts ≠ [] → ts.Pairwise (· < ·) → (∀ τ ∈ ts, pool.image τ ≠ none) →
    let d : Transcript G := ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩
    (fun _ => none) <$> signing a.transcript.task a.party pool ts msg = C.flow g a.party d ∧ s.Reached C a.party d ∧ C.at d = 3 ∧
      C.ts d = ts ∧ C.msg d = msg

def plainHooks (wide : Bool → X Vals) (pad : Pad G := State.padded) : Hooks G X := ⟨id, wide, fun _ _ => pure, pad⟩
theorem hooksOf_plain (wide : Bool → X Vals) (pad : Pad G) : hooksOf wide false pad = plainHooks wide pad := rfl
def State.Paid (a : OnlineRun G) (f : Outgoing G OutputShares) (s' : State G) : Prop := ∃ pads notes extra, ∃ m : Option Vals,
  ((∀ v, f.holds v) → m.isSome) ∧ s' = { s with fast := { s.fast with
    pads := pads, notes := notes, extra := extra, marks := m.toList.map ((a.party, a.transcript), ·) ++ s.fast.marks } }
def Pad.Fits (pad : Pad G) : Prop := ∀ a f x s, ∀ r ∈ (fixed g (pad a f x s)).support, s.Paid a f r.2
structure Well (ds : List (Due G)) : Prop where
  sane : w.Sane Task.plan
  owes : w.Owes ds
  tidy : s.Tidy g (w.crowds ds)
  holds : ∀ a ∈ w.runs, (s.share a.transcript.task a.party).isSome
  keys : ∀ (no : ℕ) (D : Due G), ds[no]? = some D → (∀ j ∈ D.base.afterCommit.task.parties \ G.corrupt, s.share D.base.afterCommit.task j = some (D.key j)) ∧
    ∀ S key, (∃ K, D.base.afterCommit.task = .batch S key K) ∨ (∃ ρ, D.base.afterCommit.task = .reshare S key ρ) → key.runNo < no
  entered : ∀ a ∈ s.runs, ∀ D ∈ ds[a.own.1]?, w.Entered D.base a.party
  fit : ∀ C ∈ w.crowds ds, C.t matches .keygen _ →
    ∃ c : ℕ → OutputShares, ∀ j ∈ C.t.parties \ G.corrupt, ∀ x, x ≠ .pad → x ≠ .wideMask → C.E j x = curve C.t.f (c · x) (G.point j)
  fits : ∀ C ∈ w.crowds ds, C.t matches .batch .. →
    ∃ c : ℕ → OutputShares, ∀ j ∈ C.t.parties \ G.corrupt, ∀ x, x ≠ .pad → x ≠ .wideMask → x ≠ .key → C.E j x = curve C.t.f (c · x) (G.point j)
  shorts : s.Shorts g (w.crowds ds)
structure Ready (ds : List (Due G)) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) : Prop where
  well : Well w g s ds
  run : a ∈ w.runs ∧ a.result = some κ ∧ a.transcript.sid = some I
  fresh : ∀ b ∈ s.runs, b.party = a.party → b.own.1 ≠ (w.entryAt I a κ).runNo
def State.takes (t : Task G) (j : Party G) : Bool := (s.share t j).isSome
def Kept' : Prop := ∀ (G : Setup) g, G.Ok → Well World.empty g (GameState.init (G := G)).2 [] ∧ ∀ (w : World G) s ds, Well w g s ds →
  (∀ w', w'.Sane Task.plan → w.Goes s.takes w' → Well w' g s ds) ∧
  (∀ w' a κ I, w.Passing s.takes w' a κ I → if (w.committed.lookup I).isSome then Ready w' g s ds a κ I else
    w'.Sound Task.plan a.transcript → ∀ aim π (u : Party G → Vals),
      Ready (w'.with I (w'.added a κ aim π + fun j => Pi.single .wideMask (u j))) g s (ds ++ [w'.due a κ s]) a κ I) ∧
  (∀ a κ I wide pad, Ready w g s ds a κ I → ∀ r ∈ (fixed g (State.enter (plainHooks wide pad) (w.entryAt I a κ) s)).support,
    Well w g r.2 ds) ∧
  ∀ x wide pad, Pad.Fits g pad → ∀ r ∈ (fixed g (State.answer (plainHooks wide pad) x s)).support, Well w g r.2 ds
end MoulinHelped.Adaptive
