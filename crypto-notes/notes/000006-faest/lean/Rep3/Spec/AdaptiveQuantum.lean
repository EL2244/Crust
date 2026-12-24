import Rep3.Spec.AdaptiveGame
import Rep3.Spec.QuantumComposition
/-!
# One adaptive corruption by a quantum adversary

This is `AdaptiveGame.lean` for an adversary with a quantum register, as in `QuantumComposition.lean`. The corruption is a classical
call. The headers of those files list the differences from the paper. The proofs are in `Rep3/EndToEnd/AdaptiveQuantum.lean`.
-/
namespace Faest.Rep3.E2E.Adaptive

structure QuantumAttacker (C : Ctx) where
  d : Nat
  run : Option (PK C.P) → QProg (Requests C) C.P.M d (Bits × List Bits)

def QuantumAttacker.Bounded {C : Ctx} (A : QuantumAttacker C) (qh qr qs : Nat) : Prop := ∀ start,
  (∀ t, (A.run start).AtMost (fun _ => false) (·.tag = t) qh) ∧
  (A.run start).AtMost (Request.is Call.isRequest) (fun _ => false) qr ∧ (A.run start).AtMost (Request.is Call.isSign) (fun _ => false) qs

/-- As `advantage`. -/
def quantumAdvantage (D : Scenario) (strong : Bool) (A : QuantumAttacker D.C) : Rat :=
  quantumProb D.H <| (QProg.ofProg D.drawOwner).bind fun owner =>
    (((A.run (owner.map (·.pk))).against (oracles D (realBox D) owner) {}).against (drawKeys D.C _) []).bind fun r =>
      .pure (wins D owner strong r.1.1 r.1.2)

/-- As `guessing`. -/
def quantumGuessing (D : Scenario) (guess : Option Party) (A : QuantumAttacker D.C) : QuantumAdversary D.C := ⟨A.d, fun start =>
  (((A.run (start.map (·.1))).against (copy D guess start) {}).against (drawKeys D.C _) []).bind (.pure ·.1.1)⟩

def QuantumGuessing : Prop := ∀ (D : Scenario) (A : QuantumAttacker D.C),
  (∀ strong, quantumAdvantage D strong A ≤ overGuesses fun c => (D.corrupting c).quantumAdvantage strong (quantumGuessing D c A)) ∧
  ∀ c qh qr qs, A.Bounded qh qr qs → (quantumGuessing D c A).Bounded qh qr qs

def QuantumAdaptiveComposes : Prop := ∀ (D : Scenario) M, D.Standard → D.Realised M (170 / 2 ^ 128) →
  ∀ (A : QuantumAttacker D.C) qh qr qs, A.Bounded qh qr qs → ∀ strong η, 0 ≤ η →
    quantumAdvantage D strong A ≤ overGuesses fun c => (D.corrupting c).quantumBound M strong (quantumGuessing D c A) qr η

end Faest.Rep3.E2E.Adaptive
