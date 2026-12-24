import MoulinMajority.Proof.Packed.FindPlan
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Witness.Packed.Spec
import MoulinMajority.Witness.Runs.PlanMore
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset MoulinMajority
open Moulin.Engine (nth)
variable {G : Setup}

def TrueExists : Prop := Each fun G t => ∃ (γ : ℕ → Broadcast G) (o : Party G → PartyState G), TrueUpTo t γ o 17 ∧
  ¬ Unlucky t (values t (pointsOf t o))

def TrueRunSums : Prop := Each fun G t => ∀ (γ : ℕ → Broadcast G) (o : Party G → PartyState G), TrueUpTo t γ o 17 → Lists t (course t γ) →
  (∀ e < 2 * (plan t).k1 - 2, nth (course t γ).τ₂ e = sum2 t (course t γ) (values t (pointsOf t o)) e) ∧
  ∀ e < 2 * (plan t).k2, nth (course t γ).τ₄ e = sum4 t (course t γ) (values t (pointsOf t o)) e

def ReadyAt (t : Task G) (z : Play G) : Prop :=
  ∀ j ∈ t.signers \ G.corrupt, ∃ a ∈ z.2.1.runs, a.party = j ∧ a.transcript.task = t.afterCommit ∧ (∃ p, a.result = some (some p)) ∧ Tied t z j a.transcript.past
def LockedAt (g : Oracles) (t : Task G) (z : Play G) (c : ℕ) (a : PrepRun G) : Prop :=
  z.1.runs[c]? = some a ∧ a.transcript.task = t ∧ a.party ∉ t.signers ∧ a.party ∉ G.corrupt ∧ (∃ y ∈ a.log.head?, y.1.step matches .commit) ∧
  a.wait.isSome ∧ ∀ r p, ∀ y ∈ (step Task.plan (at' Task.plan g) (.reply c r p) z).support, ∃ b ∈ y.2.1.runs[c]?, b.wait = none ∧ b.result = none
def SoundAt (t : Task G) (z y : Play G) : Prop := ∃ a ∈ y.1.runs, ∃ I ∈ a.transcript.sid, a.transcript.task = t ∧ a.result.isSome ∧
  z.1.committed.lookup I = none ∧ (y.1.committed.lookup I).isSome ∧ y.1.Sound Task.plan a.transcript
def SignedAt (t : Task G) (key : KeyInfo) (z : Play G) : Prop :=
  ∃ y ∈ z.2.1.sessions, y.1 = key.keyNo ∧ y.2.1.task = t.afterCommit ∧ z.2.1.Signed y.2.1 ∧
    ∀ j ∈ t.signers \ G.corrupt, ∃ a ∈ z.2.1.runs, a.party = j ∧ a.transcript.task = y.2.1.task ∧ y.2.1.past <:+ a.transcript.past ∧ a.log.length = 6 ∧
      Tied t z j y.2.1.past

def KeyFive (g : Oracles) (G : Setup) (z : Play G) (key : KeyInfo) : Prop := Five G ∧ key.committee = 0 ∧
  (∃ xs, Witness.Path Task.plan g Play.init xs z) ∧ Stored z 0 key ∧ (∀ j ∉ G.corrupt, (j, key) ∈ z.2.1.reports) ∧
  Fits z (univ \ G.corrupt) 1 key ∧ Room z (tp key 4) ∧ (∀ b ∈ z.1.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) ∧
  (∀ a ∈ z.1.runs, a.transcript.task = .keygen 0) ∧ ∀ p ∈ z.1.committed, p.1.1 = .keygen 0
def BatchLifts (G : Setup) (g : Oracles) : Prop := ∀ (z : Play G) (key : KeyInfo), KeyFive g G z key → z.2.1.attemptsSpent = 0 →
  ∃ (xs ys ws : List (Move G)) (x : Move G) (y₀ y z' z'' : Play G) (c : ℕ) (a : PrepRun G),
    Witness.Path Task.plan g z xs y₀ ∧ Witness.Path Task.plan g y₀ [x] y ∧
    Witness.Path Task.plan g y ys z' ∧ Witness.Path Task.plan g z' ws z'' ∧ (tp key 4 : Task G).Ok ∧
    SoundAt (tp key 4) y₀ y ∧ AllPassed (tp key 4) z' ∧ ReadyAt (tp key 4) z' ∧ LockedAt g (tp key 4) z' c a ∧
    SignedAt (tp key 4) key z''
def ShowsLifts (G : Setup) (g : Oracles) : Prop := ∀ (z : Play G) (key : KeyInfo), KeyFive g G z key →
  ∃ (ys : List (Move G)) (z' : Play G) (c : ℕ) (a : PrepRun G), Witness.Path Task.plan g z ys z' ∧ z'.1.runs[c]? = some a ∧
    a.transcript.task = tp key 4 ∧ a.party ∉ (tp key 4 : Task G).signers ∧ a.party ∉ G.corrupt ∧
    ∃ y ∈ (step Task.plan (at' Task.plan g) (.abort c) z').support, y.1 matches .disclosed ..
end MoulinMajority.Packed.Wit
