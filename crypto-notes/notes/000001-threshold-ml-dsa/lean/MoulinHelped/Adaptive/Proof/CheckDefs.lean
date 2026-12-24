import MoulinHelped.Adaptive.Proof.SaneBase
import MoulinHelped.Adaptive.Static.Proof.Soundness.All
/-! # One session of the game with falls, seen as a static game

For a session I and a set C, the view keeps the runs of I at parties outside C, names their streams with all other parties, and puts
idle runs at all other places. While no party of I outside C has fallen and nobody has passed in I, the view moves as the static game
at the corrupt set C does. -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}

/-- The game with falls at the table g. -/
def Host (g : Oracles) (x : Act G) (z : Stand G) : PMF (x.Reply × Stand G) := fixed g (Stand.answer x z)
/-- A session and a set of parties. -/
structure Spot (G : Setup) where (I : SessionId G) (C : Finset (Party G))
variable (S : Spot G) (z : Stand G)
/-- The parties of the session outside the set. -/
def Spot.crew : Finset (Party G) := S.I.1.parties \ S.C
/-- The set may be corrupt, and the session is a key generation or a batch of a kind whose cap is not 0. -/
structure Spot.Ok : Prop where
  (ok : @Setup.Ok (Bad.of S.C) G) (task : S.I.1.Ok) (plain : S.I.1.receivers = ∅) (cap : 0 < S.I.1.cap.2)
/-- The table moves streams inside the crew alone. -/
def Spot.Inner (D : Table G) : Prop := ∀ i j, i ∉ S.crew ∨ j ∉ S.crew → D i j = 0
/-- The streams of session I move by D. -/
def bump (I : SessionId G) (D : Table G) : Stand G := { z with w := z.w.bump I D }
/-- The streams T of session I are drawn. -/
def add (I : SessionId G) (T : Table G) : Stand G := { z with w := { z.w with tables := (I, T) :: z.w.tables } }
/-- No party of the crew has fallen, and nobody has passed in the session. -/
def Live : Prop := Disjoint z.fallen S.crew ∧ z.w.committed.lookup S.I = none
/-- What the view needs of the runs. -/
def Tame : Prop := ∀ c a, z.w.runs[c]? = some a → (a.transcript.task.Ok ∧ a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers) ∧
  (∀ J ∈ a.transcript.sid, J.2.1 a.party = some (.inl c) ∧ (z.w.tables.lookup J).isSome) ∧
  (a.transcript.past = [] → a.log = [({}, {})] ∧ a.own.1.received = 0 ∧ a.own.2 = 0 ∧ a.result = none)

/-- A run that has got no reply. -/
def idle (j : Party G) (t : Task G) (k : Option (Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G))) : PrepRun G :=
  ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], k, none⟩
/-- The greatest party of the crew. -/
def Spot.spare (d : Party G) : Party G := if h : S.crew.Nonempty then S.crew.max' h else d
/-- Run number c is the one that the session names for a party of the crew. -/
def Spot.Seat (c : ℕ) (a : PrepRun G) : Prop := a.party ∈ S.crew ∧ a.transcript.task = S.I.1 ∧ S.I.2.1 a.party = some (.inl c)
/-- All that run a holds. -/
def owned (a : PrepRun G) : PartyState G := letI := Bad.of z.fallen; z.w.own a
/-- The run with its streams to the set named, and none named to parties outside the session. -/
def mask (a : PrepRun G) : PrepRun G :=
  let named (j : Party G) := if j ∈ S.C then some ((owned z a).streams j) else if j ∈ S.I.1.parties then a.own.1.named j else none
  { a with own := ({ a.own.1 with named := named }, a.own.2) }
/-- What the view holds at place c. -/
def seen (c : ℕ) (a : PrepRun G) : PrepRun G :=
  if S.Seat c a then (if a.transcript.sid = some S.I then mask S z a else idle a.party S.I.1 (if a.transcript.past = [] then a.wait else none))
  else idle (S.spare a.party) S.I.1 (S.I.1.plan.party S.I.1 (S.spare a.party)).cont
/-- The streams of party i in the session. -/
def keys (i : Party G) : Party G → PairStreams × PairStreams :=
  (z.w.runs.find? fun b => b.party = i ∧ b.transcript.sid = some S.I).elim 0 fun b => (owned z b).streams
/-- The table of the view. -/
def table : Table G := fun i j => if i ∈ S.crew ∧ j ∈ S.crew then (z.w.tables.lookup S.I).getD 0 i j
  else if i ∈ S.crew then (keys S z i j).1 else if j ∈ S.crew then (keys S z j i).2 else 0
/-- The view. -/
def view : World G where
  runs := z.w.runs.mapIdx (seen S z)
  tags := z.w.tags.filter fun τ => τ.1 ∈ S.crew ∧ τ.2.1.sid = some S.I
  tables := if ∃ a ∈ z.w.runs, a.party ∈ S.crew ∧ a.transcript.sid = some S.I then [(S.I, table S z)] else []
  committed := []
/-- The static invariants of a world at the set. -/
def Spot.Sane (V : World G) : Prop := letI := Bad.of S.C; V.Sane Task.plan
def Spot.Safe (v : ℕ) (V : World G) : Prop := letI := Bad.of S.C; V.Safe Task.plan S.I v
def Spot.Blind (v : ℕ) (V : World G) : Prop := letI := Bad.of S.C; ∀ a, ¬ V.Lister Task.plan S.I v a
def Spot.Hit (v : ℕ) (V : World G) : Prop := letI := Bad.of S.C; V.Hit Task.plan S.I v
def Spot.Dead (V : World G) : Prop := letI := Bad.of S.C; V.DeadAt S.I
/-- Nothing moves, a run starts, or a run ends. -/
def Spot.Near (V V' : World G) : Prop := letI := Bad.of S.C
  V' = V ∨ (∃ j, V.Starts j S.I.1 true ∧ V' = V.begun Task.plan j S.I.1) ∨
    ∃ c a, V.runs[c]? = some a ∧ V' = { V with runs := V.runs.set c { a with wait := none } }
/-- The world with the one table T. -/
def Spot.settab (V : World G) (T : Table G) : World G := { V with tables := [(S.I, T)] }
/-- The world has no table, or one for the session. -/
def Spot.Lone (V : World G) : Prop := V.tables = [] ∨ ∃ T, V.tables = [(S.I, T)]
/-- Run number c, which is a, goes on with steps that do not pass. -/
def go [Bad] (w : World G) (c : ℕ) (a : PrepRun G) : PreCommit G (PrepResult G) → Response G × World G
  | .send s k => (.sent (s.body (w.own a)), w.flown c a s k)
  | _ => (.quiet, { w with runs := w.runs.set c a })
/-- The dithers of run a after its next reply. -/
def dith (a : PrepRun G) : PMF (ℕ → Pair) :=
  if Draws a then nth <$> each 64 fun _ => dither a.transcript.task.roundingRow else pure a.own.2
/-- Run c, which is a, takes the reply, lies in session I after it and goes on with k. -/
def Takes (I : SessionId G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (k : PreCommit G (PrepResult G)) : Prop :=
  z.w.runs[c]? = some a ∧ (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I ∧
    letI := Bad.of z.fallen; z.w.hears c r (z.names c p) = some (.inr k)
/-- The move is such a reply to a party of the crew. -/
def On (x : Act G) : Prop := ∃ c r p a k, x = .move (.reply c r p) ∧ a.party ∈ S.crew ∧ Takes z S.I c r p a k
/-- The move makes a party of the crew disclose its streams of the session. -/
def Tells (x : Act G) : Prop := ∃ c a, x = .move (.abort c) ∧ z.w.runs[c]? = some a ∧ a.party ∈ S.crew ∧ a.transcript.sid = some S.I ∧
  a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit
/-- The state after such a reply, with the dithers v. -/
def went (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (k : PreCommit G (PrepResult G)) (v : ℕ → Pair) : Response G × Stand G :=
  letI := Bad.of z.fallen; let y := go z.w c (heard a r (z.names c p) v) k; (y.1, { z with w := y.2 })
/-- The same step in a world at the set. -/
def Spot.went (V : World G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (k : PreCommit G (PrepResult G)) (v : ℕ → Pair) :
    Response G × World G := letI := Bad.of S.C; go V c (heard a r p v) k
/-- In the world V run c, which is a, takes the reply into the session, and T gives the runs of the session what they hold in V. -/
structure Spot.Feeds (V : World G) (T : Table G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (k : PreCommit G (PrepResult G)) : Prop where
  get : V.runs[c]? = some a
  sid : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some S.I
  hears : letI := Bad.of S.C; V.hears c r p = some (.inr k)
  lone : S.Lone V
  own : letI := Bad.of S.C; ∀ b ∈ V.runs, b.transcript.sid = some S.I → (S.settab V T).own b = V.own b

/-- A family of moves of the table for coin number v, with at most N bad values. -/
structure Spot.Family (v : ℕ) {X : Type} [AddCommGroup X] (D : X → Table G) (N : ℕ) : Prop where
  zero : D 0 = 0
  inner : ∀ δ, S.Inner (D δ)
  steps : letI := Bad.of S.C; ∀ (U : Above G) aim w (s : U.σ) x, Stop.InFamily Task.plan S.I v D w → Stop.StepOk Task.plan aim S.I v D N w s x
  first : letI := Bad.of S.C; ∀ (w : World G) c r p a s k, w.Sane Task.plan → w.tables = [] → w.runs[c]? = some a → a.transcript.past = [] →
    (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some S.I → w.hears c r p = some (.inr (.send s k)) →
    (∀ j ∈ S.crew, j ≠ a.party → (heard a r p a.own.2).own.1.named j = none) → ∀ T δ,
    s.body ((S.settab w (T + D δ)).own (heard a r p a.own.2)) = s.body ((S.settab w T).own (heard a r p a.own.2))
/-- The event for one session, set and coin. -/
def Ev (v : ℕ) : Prop := S.Ok ∧ Live S z ∧ S.Hit v (view S z)
/-- Set number i among the sets of at most f members of committee ρ. -/
def pick (G : Setup) (i ρ : ℕ) : Finset (Party G) := ((G.members ρ).powerset.filter fun C => #C ≤ G.f ρ).toList.getD i ∅
/-- The event for the session with table number k and set number i. -/
def EvAt (k i : ℕ) : Prop := ∃ I ∈ z.w.ridAt k, ∃ v < 4, Ev ⟨I, pick G i I.1.committee⟩ z v
/-- The invariant of the game. -/
def Good : Prop := z.Sane ∧ ∀ S : Spot G, S.Ok → Live S z → S.Sane (view S z)
end MoulinHelped.Adaptive.Chk
