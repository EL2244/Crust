import Shamir.Spec.AdaptiveGame
import Shamir.Spec.QuantumComposition
/-!
# Adaptive corruptions by a quantum adversary

This is AdaptiveGame.lean for an adversary with a quantum register. A corruption is a classical call. The proofs are in
Shamir/EndToEnd/AdaptiveQuantum.lean.
-/
namespace Faest.Shamir.E2E.Adaptive
open Rep3.E2E (quantumProb)

structure QuantumAttacker (G : Group) where
  d : Nat
  run : Option (PK G.C.P) → QProg (Requests G) G.C.P.M d (Bits × List Bits)

def QuantumAttacker.Bounded {G : Group} (A : QuantumAttacker G) (qh qr qs : Nat) : Prop := ∀ start,
  (∀ t, (A.run start).AtMost (fun _ => false) (·.tag = t) qh) ∧
  (A.run start).AtMost (Request.is Call.isRequest) (fun _ => false) qr ∧ (A.run start).AtMost (Request.is Call.isSign) (fun _ => false) qs

/-- As advantage. -/
def quantumAdvantage (D : Scenario) (strong : Bool) (A : QuantumAttacker D.G) : Rat :=
  quantumProb D.H <| (QProg.ofProg D.drawOwner).bind fun owner =>
    (((A.run (owner.map (·.pk))).against (oracles D (realBox D) owner) {}).against (drawKeys D.G _) []).bind fun r =>
      .pure (wins D owner strong r.1.1 r.1.2)

/-- As guessing. -/
def quantumGuessing (D : Scenario) (guess : List D.G.Party) (A : QuantumAttacker D.G) : QuantumAdversary D.G := ⟨A.d, fun start =>
  (((A.run (start.map (·.1))).against (copy D guess start) {}).against (drawKeys D.G _) []).bind (.pure ·.1.1)⟩

def QuantumGuessing : Prop := ∀ (D : Scenario) (A : QuantumAttacker D.G), 0 < D.G.t →
  (∀ strong, quantumAdvantage D strong A ≤ overGuesses D.G fun c => (D.corrupting c).quantumAdvantage strong (quantumGuessing D c A)) ∧
  ∀ c qh qr qs, A.Bounded qh qr qs → (quantumGuessing D c A).Bounded qh qr qs

def QuantumAdaptiveComposes : Prop := ∀ (D : Scenario) M, D.Standard → D.Realised M (200 / 2 ^ 128) →
  ∀ (A : QuantumAttacker D.G) qh qr qs, A.Bounded qh qr qs → ∀ strong η, 0 ≤ η →
    quantumAdvantage D strong A ≤ overGuesses D.G fun c => (D.corrupting c).quantumBound M strong (quantumGuessing D c A) qr η

def QuantumAdaptiveUnforgeable : Prop := ∀ (D : Scenario) L, (D.running L).Standard → D.ValidMenu L →
  ∀ (A : QuantumAttacker D.G) qh qr qs, A.Bounded qh qr qs → ∀ strong η, 0 ≤ η → quantumAdvantage (D.running L) strong A ≤
    overGuesses D.G fun c => ((D.running L).corrupting c).quantumBound (D.simulation L) strong (quantumGuessing (D.running L) c A) qr η

end Faest.Shamir.E2E.Adaptive
