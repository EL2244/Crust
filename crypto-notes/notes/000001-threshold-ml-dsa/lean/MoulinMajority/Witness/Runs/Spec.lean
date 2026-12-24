import MoulinMajority.Model.Coordinator
import MoulinMajority.Model.Steps
/-! # Witnesses that the games are not empty

Most statements say that some setup, table of the oracles and list of moves reach a state from the start, each step
being a possible outcome, so the event has a chance above 0. Keys: key generation among three parties stores and
reports a key. Ready: a batch commits and opens the masked key. Signs: a session sends all six rounds at each honest
party. Hands: a resharing stores at each honest receiver. Shows and Hides: an abort discloses before the commit point
and nothing after it. Named, Paired and Misfit: cheaters beside the honest coordinator lead to each kind of finding.
Refuses, Refused, Setups and CheatersExist: each test on a start refuses at some state, setups with f corrupt parties
exist, and so do cheaters. The witnesses choose oracles and draws, and bound no chance from below beyond 0. -/
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset MoulinMajority Moulin.Proof Common
variable {G : Setup}

/-- The state before the commit point, and the state after it with its mark for a loss. -/
abbrev Play (G : Setup) := World G × (State G × Bool)
/-- The game at the table g of the oracles, with the plans ρ. -/
def at' (ρ : Task G → Plan) (g : Oracles) : Mode G (Laws (later G g)) := mode' ρ (later G g) false World.ideal 0
/-- The empty state. -/
def Play.init : Play G := (World.empty, GameState.init.2, false)
/-- The moves xs can lead from z to z': each reply and next state lies in the support of its step. -/
inductive Path (ρ : Task G → Plan) (g : Oracles) : Play G → List (Move G) → Play G → Prop
  | nil (z : Play G) : Path ρ g z [] z
  | cons (x : Move G) (z : Play G) (r : x.Reply) (y : Play G) (xs : List (Move G)) (z' : Play G) :
      (r, y) ∈ (step ρ (at' ρ g) x z).support → Path ρ g y xs z' → Path ρ g z (x :: xs) z'
/-- Some moves of the game lead from the start to z. -/
def Reached (g : Oracles) (z : Play G) : Prop := ∃ xs, Path Task.plan g Play.init xs z
/-- Each honest party of committee ρ has stored a share of the key. -/
def Stored (z : Play G) (ρ : ℕ) (key : KeyInfo) : Prop := ∀ j ∈ G.members ρ \ G.corrupt, ∃ v, (j, key, v) ∈ z.2.1.stored

/-- A key generation at three parties commits, stores and reports. -/
def Keys : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo), G.Ok ∧ G.n = 3 ∧ G.members 0 = univ ∧ G.threshold 0 = 3 ∧
  Reached g z ∧ key.committee = 0 ∧ Stored z 0 key ∧ ∀ j ∉ G.corrupt, (j, key) ∈ z.2.1.reports
/-- A batch on a stored key commits and is ready at each honest party. -/
def Ready : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo) (S : Finset (Party G)) (K : ℕ), G.Ok ∧ G.n = 3 ∧
  Reached g z ∧ Stored z key.committee key ∧ (Task.batch S key K).Ok ∧
  ∀ j ∈ S \ G.corrupt, ∃ a ∈ z.2.1.runs, a.party = j ∧ a.transcript.task = .batch S key K ∧ ∃ p, a.result = some (some p)
/-- A session on that batch signs, and each honest party has sent its six messages. -/
def Signs : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo) (S : Finset (Party G)) (K : ℕ), G.Ok ∧ G.n = 3 ∧
  Reached g z ∧ Stored z key.committee key ∧ (Task.batch S key K).Ok ∧ (∃ j, (j, key) ∈ z.2.1.reports) ∧
  ∃ y ∈ z.2.1.sessions, y.1 = key.keyNo ∧ y.2.1.task = .batch S key K ∧ z.2.1.Signed y.2.1 ∧
    ∀ j ∈ S \ G.corrupt, ∃ a ∈ z.2.1.runs, a.party = j ∧ a.transcript.task = y.2.1.task ∧ y.2.1.past <:+ a.transcript.past ∧ a.log.length = 6
/-- A resharing stores the key at each honest party of the new committee. -/
def Hands : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo) (ρ : ℕ), G.Ok ∧ Reached g z ∧
  (G.members key.committee \ G.corrupt).Nonempty ∧ Stored z key.committee key ∧ ρ ≠ key.committee ∧ (G.members ρ \ G.corrupt).Nonempty ∧
  ∀ j ∈ G.members ρ \ G.corrupt, (∃ no v, (j, { key with runNo := no, committee := ρ }, v) ∈ z.2.1.stored) ∧
    ∃ a ∈ z.2.1.runs, ∃ S, a.party = j ∧ a.transcript.task = .reshare S key ρ

/-- An abort before the commit point of a batch discloses. -/
def Shows : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (c : ℕ), G.Ok ∧ Reached g z ∧
  (∃ a ∈ z.1.runs[c]?, a.transcript.task matches .batch ..) ∧ ∃ y ∈ (step Task.plan (at' Task.plan g) (.abort c) z).support, y.1 matches .disclosed ..
/-- An abort discloses nothing once the run has sent the echo on which parties commit, or once it waits for nothing. -/
def Hides : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G) stop aim k (z : World G × U.σ) c a, z.1.runs[c]? = some a →
  ((∃ y ∈ a.log.head?, y.1.step matches .commit) ∨ a.wait = none) → step ρ (mode' ρ U stop aim k) (.abort c) z =
    PMF.pure (.quiet, { z.1 with runs := z.1.runs.set c { a with wait := none } }, z.2)

/-- Some cheaters lead to a finding that names a corrupt party. -/
def Named : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ), G.Ok ∧ 0 < odds B n fun y => ∃ x ∈ y.2.2.1, ∃ i ∈ x.2.blamed, i ∈ G.corrupt
/-- Some cheaters lead to a finding with a dispute pair that holds a corrupt party. -/
def Paired : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ), G.Ok ∧ 0 < odds B n fun y => ∃ x ∈ y.2.2.1, ∃ e ∈ x.2.disputes, ¬ Disjoint e G.corrupt
/-- Some cheaters lead to a finding that names corrupt parties alone, with no pair and no silent party. -/
def Misfit : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ), G.Ok ∧ 0 < odds B n fun y => ∃ x ∈ y.2.2.1, x.2.blamed ≠ [] ∧ x.2.silent = [] ∧
  x.2.disputes = [] ∧ ∀ i ∈ x.2.blamed, i ∈ G.corrupt

/-- A start is refused and changes nothing if the task is invalid, the party is no honest member of it, a cap on runs is
reached, or the share is missing. -/
def Refuses : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G) stop aim k (z : World G × U.σ) (j : Party G) (t : Task G),
  (¬ t.Ok ∨ j ∉ (t.parties ∪ t.receivers) \ G.corrupt ∨ G.maxRuns ≤ z.1.runs.length ∨ U.takes t j z.2 = false ∨
    t.IsLeader j ∧ t.cap.2 ≤ z.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1)) →
  step ρ (mode' ρ U stop aim k) (.start j t) z = PMF.pure (.quiet, z.1, z.2)
/-- Each of the five refusals of a start occurs at a reachable state, with the tests before it passed. -/
def Refused : Prop :=
  (∃ (G : Setup) (g : Oracles) (z : Play G) (t : Task G), G.Ok ∧ Reached g z ∧ ¬ t.Ok) ∧
  (∃ (G : Setup) (g : Oracles) (z : Play G) (j : Party G) (t : Task G), G.Ok ∧ Reached g z ∧ t.Ok ∧
    j ∉ (t.parties ∪ t.receivers) \ G.corrupt) ∧
  (∃ (G : Setup) (g : Oracles) (z : Play G) (j : Party G) (t : Task G), G.Ok ∧ Reached g z ∧ t.Ok ∧
    j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ G.maxRuns ≤ z.1.runs.length) ∧
  (∃ (G : Setup) (g : Oracles) (z : Play G) (j : Party G) (t : Task G), G.Ok ∧ Reached g z ∧ t.Ok ∧
    j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ z.1.runs.length < G.maxRuns ∧ (later G g).takes t j z.2 = false) ∧
  (∃ (G : Setup) (g : Oracles) (z : Play G) (j : Party G) (t : Task G), G.Ok ∧ Reached g z ∧ t.Ok ∧
    j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ z.1.runs.length < G.maxRuns ∧ (later G g).takes t j z.2 = true ∧ t.IsLeader j ∧
    t.cap.2 ≤ z.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1))
/-- Valid setups with f corrupt parties exist at the thresholds 3 and 5. -/
def Setups : Prop := ∀ t ∈ ({3, 5} : Finset ℕ), ∃ G : Setup, G.Ok ∧ G.threshold 0 = t ∧ G.members 0 = univ ∧ #(G.members 0 ∩ G.corrupt) = G.f 0 ∧ 0 < G.f 0
/-- Cheaters exist for each setup. -/
def CheatersExist : Prop := ∀ G : Setup, Nonempty (Cheaters G)

/-- All witnesses over ideal channels. -/
def All : Prop := Keys ∧ Ready ∧ Signs ∧ Hands ∧ Shows ∧ Hides ∧ Named ∧ Paired ∧ Misfit ∧ Refuses ∧ Refused ∧ Setups ∧ CheatersExist
end MoulinMajority.Witness
