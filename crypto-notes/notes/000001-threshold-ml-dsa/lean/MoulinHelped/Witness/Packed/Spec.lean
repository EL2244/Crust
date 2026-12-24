import MoulinHelped.Proof.Packed.Plan
import MoulinHelped.Witness.Runs.Spec
/-! # Witnesses for the packed batch

One committee of five parties with threshold 3 and one corrupt party. The batch has two slots and three signers. -/
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset MoulinHelped
open Moulin.Engine (nth)
variable {G : Setup}

def Five (G : Setup) : Prop := G.Ok ∧ G.n = 5 ∧ G.members 0 = univ ∧ G.threshold 0 = 3 ∧ G.f 0 = 1 ∧ #G.corrupt = 1
def tp (key : KeyInfo) (K : ℕ) : Task G := .batch (G.members key.committee) key ⟨K, 2, 3, {1, 2, 3}⟩
def AllPassed (t : Task G) (z : Play G) : Prop := ∀ j ∈ t.holders \ G.corrupt, ∃ a ∈ z.1.runs, a.party = j ∧ a.transcript.task = t ∧ a.result.isSome
def Tied (t : Task G) (z : Play G) (j : Party G) (past : List (Broadcast G)) : Prop :=
  ∃ b ∈ z.1.runs, b.party = j ∧ b.transcript.task = t ∧ b.result.isSome ∧ b.transcript.afterCommit.past <:+ past

def Ready : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo) (K : ℕ), Five G ∧ key.committee = 0 ∧
  Reached g z ∧ Stored z 0 key ∧ (tp key K : Task G).Ok ∧ AllPassed (tp key K) z ∧
  ∀ j ∈ (tp key K : Task G).holders \ G.corrupt, ∃ a ∈ z.2.1.runs, a.party = j ∧ a.transcript.task = (tp key K : Task G).afterCommit ∧
    (∃ p, a.result = some (some p)) ∧ Tied (tp key K) z j a.transcript.past
def Signs : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo) (K : ℕ), Five G ∧ key.committee = 0 ∧
  Reached g z ∧ Stored z 0 key ∧ (tp key K : Task G).Ok ∧ (∃ j, (j, key) ∈ z.2.1.reports) ∧
  ∃ y ∈ z.2.1.sessions, y.1 = key.keyNo ∧ y.2.1.task = (tp key K : Task G).afterCommit ∧ z.2.1.Signed y.2.1 ∧
    ∀ j ∈ (tp key K : Task G).holders \ G.corrupt, ∃ a ∈ z.2.1.runs, a.party = j ∧ a.transcript.task = y.2.1.task ∧ y.2.1.past <:+ a.transcript.past ∧
      a.log.length = 6 ∧ Tied (tp key K) z j y.2.1.past
def LeaverLocks : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo) (K c : ℕ) (a : PrepRun G), Five G ∧
  key.committee = 0 ∧ Reached g z ∧ (tp key K : Task G).Ok ∧ AllPassed (tp key K) z ∧ z.1.runs[c]? = some a ∧
  a.transcript.task = tp key K ∧ a.party ∉ (tp key K : Task G).holders ∧ a.party ∉ G.corrupt ∧ (∃ y ∈ a.log.head?, y.1.step matches .commit) ∧
  a.wait.isSome ∧ ∀ r p, ∀ y ∈ (step Task.plan (at' Task.plan g) (.reply c r p) z).support, ∃ b ∈ y.2.1.runs[c]?, b.wait = none ∧ b.result = none
def LeaverShows : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo) (K c : ℕ) (a : PrepRun G), Five G ∧
  key.committee = 0 ∧ Reached g z ∧ (tp key K : Task G).Ok ∧ z.1.runs[c]? = some a ∧ a.transcript.task = tp key K ∧
  a.party ∉ (tp key K : Task G).holders ∧ a.party ∉ G.corrupt ∧
  ∃ y ∈ (step Task.plan (at' Task.plan g) (.abort c) z).support, y.1 matches .disclosed ..
def PassSound : Prop := ∃ (G : Setup) (g : Oracles) (z y : Play G) (x : Move G) (key : KeyInfo) (K : ℕ), Five G ∧
  key.committee = 0 ∧ Reached g z ∧ Witness.Path Task.plan g z [x] y ∧ (tp key K : Task G).Ok ∧
  ∃ a ∈ y.1.runs, ∃ I ∈ a.transcript.sid, a.transcript.task = tp key K ∧ a.result.isSome ∧ z.1.committed.lookup I = none ∧
    (y.1.committed.lookup I).isSome ∧ y.1.Sound Task.plan a.transcript

def Premises : Prop := ∃ (G : Setup) (t : Task G) (γ : ℕ → Broadcast G) (x : ℕ → Dealt) (V : Dealt), Ok t ∧ Goes t γ 17 ∧
  Lists t (course t γ) ∧ Met t V (course t γ).l (course t γ).l' ∧ (course t γ).σ ≠ 0 ∧
  (∀ e < 2 * (plan t).k1 - 2, nth (course t γ).τ₂ e = sum2 t (course t γ) V e) ∧
  (∀ e < 2 * (plan t).k2, nth (course t γ).τ₄ e = sum4 t (course t γ) V e) ∧ Curves t x V ∧
  ∃ S : SessionView G, S.t = t ∧ S.Keyed t.parties t.parties

def All : Prop := Ready ∧ Signs ∧ LeaverLocks ∧ LeaverShows ∧ PassSound ∧ Premises
end MoulinHelped.Packed.Wit
