import Batteries.Recycling.MonadSatisfying.Basic
import MoulinHelped.Adaptive.Proof.PatchPlan
import MoulinHelped.Adaptive.Static.Proof.Invariants.All
import MoulinHelped.Adaptive.Static.Proof.Redraw.BridgeCrew
import MoulinHelped.Adaptive.Static.Proof.Simulation.Settle
/-! # What holds of the state before the commit point in the game with falls -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
universe u
variable {G : Setup} {α β : Type}

/-- Each result of the computation x meets p. -/
def Sure {m : Type → Type u} [Functor m] (p : α → Prop) (x : m α) : Prop := SatisfiesM p x

section
variable [Bad] (ρ : Task G → Plan) (w : World G)
/-- What holds of one run, where the corrupt parties are those that have fallen. Against `World.Fine`: the party may have fallen, and then
all its streams are named. Streams between two other parties are named in a key generation alone. -/
structure World.FineF (c : ℕ) (a : PrepRun G) : Prop where
  task : a.transcript.task.Ok ∧ a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers
  gone : a.party ∈ G.corrupt → a.transcript.past ≠ [] → ∀ i, a.own.1.named i ≠ none
  nonce : ∀ r ∈ a.transcript.past.getLast?, r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length
  mate : a.transcript.past ≠ [] → w.peerRun a.transcript a.party = some a ∧ (w.index a.transcript).isSome
  sent : a.log.reverse.map (·.1) = (steps ρ a).sent a.transcript.gots
  wait : ∀ k ∈ a.wait, ∃ s, (steps ρ a).after a.transcript.gots = .send s k
  kept : ∀ κ, a.result = some κ ↔ (steps ρ a).after a.transcript.gots = .done κ
  length : a.transcript.past.length ≤ a.log.length
  tested : ∀ n r y, a.transcript.past.reverse[n]? = some r → a.log.reverse[n]? = some y → (y.1.lists → r.list a.party = y.2.entry a.party) ∧
    ∀ j ∈ y.1.echo.erase a.party \ G.corrupt, (n = 2 → a.party ∉ G.corrupt → ¬ w.KeysDiffer a j) ∧
      ∃ τ ∈ w.tags, τ.1 = j ∧ τ.2.1 = a.transcript.upto n ∧ τ.2.2 a.party = r.list j
  early : (a.transcript.past.length < 1 → a.own.1.named = fun _ => none) ∧ (a.transcript.past.length < 2 → a.own.1.received = 0) ∧
    (¬ (2 ≤ a.transcript.past.length ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0) → a.own.2 = 0) ∧
    ∀ j ∉ G.corrupt, a.party ∉ G.corrupt → a.own.1.named j ≠ none → a.transcript.task matches .keygen _
/-- Each run is fine, and the tags, tables and commits are those of the runs. No cap on a kind of run holds. -/
structure World.TidyF : Prop where
  runs : ∀ c a, w.runs[c]? = some a → w.FineF ρ c a
  count : w.runs.length ≤ G.maxRuns ∧ w.tables.length ≤ w.runs.countP (·.transcript.past ≠ [])
  tables : (w.tables.map (·.1)).Nodup
  drawn : ∀ I ∈ w.tables.map (·.1), ∃ a ∈ w.runs, a.transcript.sid = some I
  tags : ∀ τ, τ ∈ w.tags ↔ ∃ a ∈ w.runs, ∃ n y, a.log.reverse[n]? = some y ∧ a.party ∈ y.1.echo ∧ τ = (a.party, a.transcript.upto n, y.2.entry)
  passed : (w.committed.map (·.1)).Nodup ∧ ∀ I, I ∈ w.committed.map (·.1) ↔ ∃ a ∈ w.runs, a.transcript.sid = some I ∧ a.result.isSome
/-- The runs of fallen parties wait for nothing. -/
def World.Idle : Prop := ∀ a ∈ w.runs, a.party ∈ G.corrupt → a.wait = none
/-- In a resharing the private part names streams with fallen parties alone. -/
def World.Plain (c : ℕ) (p : Private G) : Prop := ∀ a ∈ w.runs[c]?, a.transcript.task.receivers ≠ ∅ → ∀ i ∉ G.corrupt, p.named i = none
/-- What one move may make of the state before the commit point, for some values of the draws. -/
inductive World.StepF : World G → Prop
  | same : StepF w
  | begun {j : Party G} {t : Task G} : t.Ok → j ∈ (t.parties ∪ t.receivers) \ G.corrupt → w.runs.length < G.maxRuns → StepF (w.begun ρ j t)
  | quiet {c : ℕ} {a : PrepRun G} : w.runs[c]? = some a → StepF { w with runs := w.runs.set c { a with wait := none } }
  | reply (μ : Mode G Id) {c : ℕ} {r : Broadcast G} {p : Private G} : w.Plain c p → StepF (answer ρ μ (.reply c r p) w).2
end

/-- The invariant of all hosts. -/
structure Stand.Tidy (z : Stand G) : Prop where
  nodup : z.falls.Nodup
  bears : G.Bears z.fallen
  tidy : letI := Bad.of z.fallen; z.w.TidyF Task.plan
  idle : letI := Bad.of z.fallen; z.w.Idle
/-- With it, each message is what the values of its run give. -/
structure Stand.Sane (z : Stand G) : Prop extends z.Tidy where
  seen : letI := Bad.of z.fallen; z.w.Seen
/-- The move keeps the falls and makes one step. -/
def Stand.Steps (z z' : Stand G) : Prop := z'.falls = z.falls ∧ letI := Bad.of z.fallen; z.w.StepF Task.plan z'.w
/-- A run as `World.frozen` leaves it. -/
def World.freeze (w : World G) (F D : Finset (Party G)) (a : PrepRun G) : PrepRun G := letI := Bad.of F
  { a with own := ({ a.own.1 with named := fun i => if a.transcript.past ≠ [] ∧ (i ∈ D ∨ a.party ∈ D) then some ((w.own a).streams i) else a.own.1.named i }, a.own.2) }
/-- A run as the fall of j leaves it. -/
def Stand.leave (z : Stand G) (j : Party G) (a : PrepRun G) : PrepRun G := letI := Bad.of z.fallen
  { a with
    own := ({ a.own.1 with named := fun i => if a.transcript.past ≠ [] ∧ (i = j ∨ a.party = j) then some ((z.w.own a).streams i) else a.own.1.named i }, a.own.2)
    wait := if a.party = j then none else a.wait }
end MoulinHelped.Adaptive
