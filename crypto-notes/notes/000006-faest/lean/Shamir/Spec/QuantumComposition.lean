import Shamir.Spec.Composition
import Rep3.Spec.QuantumComposition
/-!
# Corollary cor:e2e-shamir against quantum adversaries

The game and the reductions are those of RealGame.lean and RealReductions.lean, for an adversary that has a quantum register, as in
Rep3/Spec/QuantumComposition.lean. The finder for the hash of the comparisons stops at the first collision, so that an adversary that
aborts later does not hide it. The proofs are in Shamir/EndToEnd/Quantum.lean.
-/
namespace Faest.Shamir.E2E
open Rep3.E2E (quantumProb quantumAdvCtr advCtr)
open Prog hiding pure bind

structure QuantumAdversary (G : Group) where
  d : Nat
  run : Dealt G → QProg (Api G) G.C.P.M d (Bits × List Bits)

/-- As Adversary.Bounded, with at most qh queries in superposition to each hash. No term of the bound mentions qh. -/
def QuantumAdversary.Bounded {G : Group} (A : QuantumAdversary G) (qh qr qs : Nat) : Prop := ∀ start,
  (∀ t, (A.run start).AtMost (fun _ => false) (·.tag = t) qh) ∧
  (A.run start).AtMost Call.isRequest (fun _ => false) qr ∧ (A.run start).AtMost Call.isSign (fun _ => false) qs

/-- Answer the classical calls by h, and stop as soon as found returns something. -/
def untilFound {S S' : Sig} {m d : Nat} {α β σ : Type} (h : (q : S.Q) → σ → Prog S' (S.R q × σ)) (found : σ → Option β) :
    QProg S m d α → σ → QProg S' m d (Option β)
  | .pure _, _ => .pure none
  | .unif n k, s => .unif n fun i => untilFound h found (k i) s
  | .query q k, s => (QProg.ofProg (h q s)).bind fun r => if (found r.2).isSome then .pure (found r.2) else untilFound h found (k r.1) r.2
  | .gate U hU k, s => .gate U hU (untilFound h found k s)
  | .measure b k, s => .measure b fun r => untilFound h found (k r) s
  | .qquery x put hk k, s => .qquery x put hk (untilFound h found k s)

namespace Scenario
variable (D : Scenario) (M : Simulation D.G) (strong : Bool) (A : QuantumAdversary D.G)

/-- As experiment. -/
def quantumExperiment : QProg (Boxes D.G) D.C.P.M A.d Bool :=
  (QProg.ofProg D.drawOwner).bind fun owner =>
  (((A.run (D.told owner)).against (D.parties owner) {}).against (keys D.G) []).bind fun r => .pure (D.wins owner strong r.1.1 r.1.2)

/-- As advantage. -/
def quantumAdvantage : Rat := quantumProb D.H (((D.quantumExperiment strong A).against (realBoxes D) fun _ => {}).bind (.pure ·.1))

/-- As distinguisher. -/
def quantumDistinguisher : QProg Rep3.E2E.Streams D.C.P.M A.d Bool :=
  ((D.quantumExperiment strong A).against D.givenStreams fun _ => {}).bind (.pure ·.1)

/-- As finder. -/
def quantumFinder : QProg Sig.empty D.C.P.M A.d (Option (Msg × Msg)) :=
  untilFound (S := Boxes D.G) (σ := Boxed D.G × List (Job D.G))
    (fun (m : Move D.G) s => (D.idealBoxes M D.runProgram m s.1).bind fun x => .pure (x.1, x.2, m.job :: s.2))
    (fun s => (s.2.filterMap (D.pairOf M s.1)).find? (D.frame .keyGen).collides) (D.quantumExperiment strong A) (fun _ => ({}, none), [])

def quantumAdvHash : Rat := quantumProb D.H ((D.quantumFinder M strong A).bind fun x => .pure (x.any (D.frame .keyGen).collides))

/-- As forger. -/
def quantumForger : Static.QuantumForger D.G := ⟨A.d, fun pk shares =>
  (QProg.ofProg (D.generated pk (fun i => (shares i).getD default) (D.retries + 1))).bind fun o =>
  ((A.run (if D.dealt then some (pk, shares) else none)).against
    (D.simulatedParties M pk ((D.roles .keyGen).only D.corrupted o)) {}).bind (.pure ·.1)⟩

/-- As bound. -/
def quantumBound (qr : Nat) (η : Rat) : Rat :=
  quantumAdvCtr D.H D.counter η (D.quantumDistinguisher strong A) + (1 + η) *
    (qProbWith D.H (D.C.qPreGame strong (Static.quantumReduction D.setup (D.quantumForger M A)))
      + qProbWith D.H (Static.quantumCollision D.setup (D.quantumForger M A))
      + Static.qAdvPrf (G := D.G) (qProbWith D.H) D.prf (Static.quantumExperiment D.setup strong (D.quantumForger M A))
      + D.quantumAdvHash M strong A + ((203 * (D.qp + 1) + qr : Nat) : Rat) / 2 ^ 128)

end Scenario

def QuantumComposes : Prop := ∀ (D : Scenario) M, D.Standard → D.Realised M (200 / 2 ^ 128) →
  ∀ (A : QuantumAdversary D.G) qh qr qs, A.Bounded qh qr qs → ∀ strong η, 0 ≤ η →
    D.quantumAdvantage strong A ≤ D.quantumBound M strong A qr η

/-- As Resources. -/
def QuantumResources : Prop := ∀ (D : Scenario) M, D.Standard → ∀ (A : QuantumAdversary D.G) qh qr qs, A.Bounded qh qr qs →
  (∀ strong, (D.quantumDistinguisher strong A).AtMost (fun _ => true) (fun _ => false) ((D.qp + 1) * D.ids.countP (hidden D.corrupted))) ∧
  ∀ pk, let B := (Static.quantumReduction D.setup (D.quantumForger M A)).run pk
    B.AtMost Ctx.PreQ.isSign (fun _ => false) (if D.dealt then qs else 0) ∧ B.AtMost Ctx.PreQ.isPre (fun _ => false) D.qp

/-- A classical adversary is a quantum one that leaves its register alone, with the same budget, advantage and reductions. The finder
that stops early succeeds at least as often. -/
def QuantumExtends : Prop := ∀ (D : Scenario) (A : Adversary D.G),
  let Q : QuantumAdversary D.G := ⟨1, fun start => .ofProg (A start)⟩
  (∀ qr qs, A.Bounded qr qs → Q.Bounded 0 qr qs) ∧ (∀ strong, D.quantumAdvantage strong Q = D.advantage strong A) ∧
  (∀ strong η, quantumAdvCtr D.H D.counter η (D.quantumDistinguisher strong Q) = advCtr D.counter η (D.distinguisher strong A)) ∧
  (∀ M strong, D.advHash M strong A ≤ D.quantumAdvHash M strong Q) ∧
  ∀ M pk shares, (D.quantumForger M Q).run pk shares = .ofProg (D.forger M A pk shares)

/-- As Unforgeable. -/
def QuantumUnforgeable : Prop := ∀ (D : Scenario) L, (D.running L).Standard → D.ValidMenu L →
  ∀ (A : QuantumAdversary D.G) qh qr qs, A.Bounded qh qr qs → ∀ strong η, 0 ≤ η →
    (D.running L).quantumAdvantage strong A ≤ (D.running L).quantumBound (D.simulation L) strong A qr η

end Faest.Shamir.E2E
