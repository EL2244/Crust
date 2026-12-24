import Rep3.Spec.Composition
import Potluck.Spec.QuantumStatic
/-!
# Theorem `thm:e2e` against quantum adversaries, given that each instance realises the box

The game and the reductions are those of `RealGame.lean` and `RealReductions.lean`, for an adversary that has a quantum register. The
honest parties and all messages are classical. The hash, the PRF and AES are fixed functions, so the adversary can evaluate them in
superposition with its own gates; it may also query the hash. The hypothesis on the protocol is that of `Composition.lean`, since it is
about unbounded environments. The reductions run the adversary once and never touch its register.

**Differences from the paper.** Those of `Composition.lean`. Also, amplitudes are rational and the register has a finite dimension
(see `Faest/Spec/QProb.lean`).
-/
namespace Faest.Rep3.E2E
open Prog hiding pure bind

structure QuantumAdversary (C : Ctx) where
  d : Nat
  run : Dealt C → QProg (Api C) C.P.M d (Bits × List Bits)

/-- As `Adversary.Bounded`, with at most `qh` queries in superposition to each hash. No term of the bound mentions `qh`. -/
def QuantumAdversary.Bounded {C : Ctx} (A : QuantumAdversary C) (qh qr qs : Nat) : Prop := ∀ start,
  (∀ t, (A.run start).AtMost (fun _ => false) (·.tag = t) qh) ∧
  (A.run start).AtMost Call.isRequest (fun _ => false) qr ∧ (A.run start).AtMost Call.isSign (fun _ => false) qs

/-- The probability that a quantum program with no classical oracle outputs `true`, when the hash is `H`. -/
def quantumProb {m d : Nat} (H : Query → BitVec m) (p : QProg Sig.empty m d Bool) : Rat := qProbWith H (p.lift fun q => Empty.elim q)

/-- As `advCtr`. The distinguisher reads the streams classically. -/
def quantumAdvCtr {m d : Nat} (H : Query → BitVec m) (counter : Nat → BitVec 128) (η : Rat) (D' : QProg Streams m d Bool) : Rat :=
  max 0 (quantumProb H (D'.lift (S := Streams) (ctrStreams counter)) - (1 + η) * quantumProb H (D'.lift (S := Streams) bits))

namespace Scenario
variable (D : Scenario) (M : Simulation D.C) (strong : Bool) (A : QuantumAdversary D.C)

/-- As `experiment`. -/
def quantumExperiment : QProg (Boxes D.C) D.C.P.M A.d Bool :=
  (QProg.ofProg D.drawOwner).bind fun owner =>
  (((A.run (D.told owner)).against (D.parties owner) {}).against (keys D.C) []).bind fun r => .pure (D.wins owner strong r.1.1 r.1.2)

/-- As `advantage`. -/
def quantumAdvantage : Rat := quantumProb D.H (((D.quantumExperiment strong A).against (realBoxes D) fun _ => {}).bind (.pure ·.1))

/-- As `distinguisher`. -/
def quantumDistinguisher : QProg Streams D.C.P.M A.d Bool :=
  ((D.quantumExperiment strong A).against (D.givenStreams M) fun _ => {}).bind (.pure ·.1)

/-- As `forger`. -/
def quantumForger : Static.QuantumForger (trio D.C) := ⟨A.d, fun pk shares =>
  (QProg.ofProg (D.generated pk (fun i => (shares i).getD default) (D.retries + 1))).bind fun o =>
  ((A.run (if D.dealt then some (pk, D.corrupt.bind shares) else none)).against
    (D.simulatedParties M pk ((withhold D.helper o).leak D.corrupt)) {}).bind (.pure ·.1)⟩

/-- As `bound`. -/
def quantumBound (qr : Nat) (η : Rat) : Rat :=
  quantumAdvCtr D.H D.counter η (D.quantumDistinguisher M strong A) + (1 + η) *
    (qProbWith D.H (D.C.qPreGame strong (Static.quantumReduction D.setup (D.quantumForger M A)))
      + qProbWith D.H (Static.quantumCollision D.setup (D.quantumForger M A))
      + Static.qAdvPrf (G := trio D.C) (qProbWith D.H) D.prf (Static.quantumExperiment D.setup strong (D.quantumForger M A))
      + ((173 * (D.qp + 1) + qr : Nat) : Rat) / 2 ^ 128)

end Scenario

def QuantumComposes : Prop := ∀ (D : Scenario) M, D.Standard → D.Realised M (170 / 2 ^ 128) →
  ∀ (A : QuantumAdversary D.C) qh qr qs, A.Bounded qh qr qs → ∀ strong η, 0 ≤ η →
    D.quantumAdvantage strong A ≤ D.quantumBound M strong A qr η

/-- As `Resources`. -/
def QuantumResources : Prop := ∀ (D : Scenario) M, D.Standard → ∀ (A : QuantumAdversary D.C) qh qr qs, A.Bounded qh qr qs →
  (∀ strong, (D.quantumDistinguisher M strong A).AtMost (fun _ => true) (fun _ => false) (D.qp + 1)) ∧
  ∀ pk, let B := (Static.quantumReduction D.setup (D.quantumForger M A)).run pk
    B.AtMost Ctx.PreQ.isSign (fun _ => false) (if D.dealt then qs else 0) ∧ B.AtMost Ctx.PreQ.isPre (fun _ => false) D.qp

/-- A classical adversary is a quantum one that leaves its register alone, with the same budget, advantage and reductions. -/
def QuantumExtends : Prop := ∀ (D : Scenario) (A : Adversary D.C),
  let Q : QuantumAdversary D.C := ⟨1, fun start => .ofProg (A start)⟩
  (∀ qr qs, A.Bounded qr qs → Q.Bounded 0 qr qs) ∧ (∀ strong, D.quantumAdvantage strong Q = D.advantage strong A) ∧
  (∀ M strong η, quantumAdvCtr D.H D.counter η (D.quantumDistinguisher M strong Q) = advCtr D.counter η (D.distinguisher M strong A)) ∧
  ∀ M pk shares, (D.quantumForger M Q).run pk shares = .ofProg (D.forger M A pk shares)

end Faest.Rep3.E2E
