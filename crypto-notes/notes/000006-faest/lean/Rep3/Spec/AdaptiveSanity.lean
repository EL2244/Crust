import Rep3.Spec.AdaptiveQuantum
import Rep3.Spec.RealSanity
import Potluck.Spec.Deployment
/-!
# The adaptive and the quantum games are tied to that of `RealGame.lean`

With these statements the evidence of `RealSanity.lean` carries over. The proofs are in `Rep3/EndToEnd/AdaptiveSanity.lean`.
-/
namespace Faest.Rep3.E2E
open Prog hiding pure bind

namespace Adaptive

/-- As `advantage`, up to the test `wins`. -/
def play (D : Scenario) (A : Attacker D.C) : Prog Sig.empty (Option (Owner D.C) × (Bits × List Bits) × Game D.C) := do
  let owner ← D.drawOwner
  let r ← ((A (owner.map (·.pk))).simulate (oracles D (realBox D) owner) {}).simulate (drawKeys D.C _) []
  pure (owner, r.1)

def PlayIsTheGame : Prop := ∀ (D : Scenario) strong A,
  advantage D strong A = ((play D A).bind fun r => .pure (wins D r.1 strong r.2.1 r.2.2)).prob

/-- The winning condition is that of the games with an ideal box, on the votes of the parties that stayed honest. -/
def SameWins : Prop := ∀ (D : Scenario) owner strong out (s : Game D.C) pre,
  let D' := D.corrupting s.corrupt
  let t := (trio D.C).honestPart (Sanity.ledger D' s.memory pre)
  wins D owner strong out s = Sanity.groupWins D' owner s.memory ((trio D.C).singleUse t) strong t out

/-- At any time a call is answered as in the static game whose corrupt party is the one corrupted by then. -/
def CallsAreStatic : Prop := ∀ (D : Scenario) owner (s : Game D.C) q ring,
  let D' := D.corrupting s.corrupt
  let nets (runs : Job → Run D.C) job := net D s.corrupt job (runs job)
  (((oracles D (realBox D) owner (.call q) s).simulate (drawKeys D.C _) ring).bind fun r =>
    .pure (r.1.1, r.1.2.corrupt, r.1.2.memory, r.2, nets r.1.2.runs)) =
  (((D'.parties owner q s.memory).simulate (keys D.C) ring).simulate (realBoxes D') (nets s.runs)).bind fun r =>
    .pure (r.1.1.1, s.corrupt, r.1.1.2, r.1.2, r.2)

/-- A late corruption shows the party's shares, all that determines its process in every instance, and then each key that it holds. -/
def LateCorruptionShows : Prop := ∀ (D : Scenario) owner (s : Game D.C) i, s.corrupt = none →
  let s' := { s with corrupt := some i }
  ∃ e, oracles D (realBox D) owner (.corrupt i) s = .pure (some e, s') ∧ e.share = owner.map (·.share i) ∧
    (∀ job, (net D none job (s.runs job)).trace i =
      (net D none job ⟨fun _ => e.joins job, fun j _ => e.received job j⟩).trace i) ∧
    ∀ name, i ∈ name.2 → oracles D (realBox D) owner (.key name) s' = .query (.inr name) fun key => .pure (some key, s')

/-- As `Sanity.LeakBeatsBound`, which with `StaticIsAdaptive` gives the advantage. -/
def LeakBeatsBound : Prop := ∀ D : Scenario, D.Standard → ∀ strong η, 0 ≤ η →
  (overGuesses fun c => (D.corrupting c).bound (Sanity.mute D.C) strong (guessing D c (atOnce none (Sanity.careful D))) 0 η) =
    4 * ((1 + η) * (((173 * (D.qp + 1) : Nat) : Rat) / 2 ^ 128))

/-- As `E2E.QuantumExtends`. -/
def QuantumExtends : Prop := ∀ (D : Scenario) (A : Attacker D.C),
  let Q : QuantumAttacker D.C := ⟨1, fun start => .ofProg (A start)⟩
  (∀ strong, quantumAdvantage D strong Q = advantage D strong A) ∧
  ∀ c, quantumGuessing D c Q = ⟨1, fun start => .ofProg (guessing D c A start)⟩

end Adaptive

/-- On classical adversaries the quantum bound is the classical one. -/
def QuantumBoundExtends : Prop := ∀ (D : Scenario) M strong (A : Adversary D.C) qr η,
  D.quantumBound M strong ⟨1, fun start => .ofProg (A start)⟩ qr η = D.bound M strong A qr η

/-- A program with at most `n` calls in all is within the budgets `n`. -/
def BudgetsCount : Prop := ∀ (C : Ctx) n,
  (∀ A : Adversary C, (∀ start, (A start).AtMost (fun _ => true) n) → A.Bounded n n) ∧
  (∀ A : Adaptive.Attacker C, (∀ start, (A start).AtMost (fun _ => true) n) → A.Bounded n n) ∧
  (∀ A : QuantumAdversary C, (∀ start, (A.run start).AtMost (fun _ => true) (fun _ => true) n) → A.Bounded n n n) ∧
  ∀ A : Adaptive.QuantumAttacker C, (∀ start, (A.run start).AtMost (fun _ => true) (fun _ => true) n) → A.Bounded n n n

end Faest.Rep3.E2E
