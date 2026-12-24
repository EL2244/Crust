import Potluck.Spec.ThresholdStatement
import Potluck.Spec.SingleUse
import Potluck.Spec.QuantumStatement
/-!
# The threshold protocol against quantum forgers that corrupt adaptively

The game, the simulator and the collision finder are those of `Protocol.lean` and `ThresholdReduction.lean`, for a
forger that has a quantum register and may query the hash functions of FAEST′ in superposition. The proofs are in
`Potluck/Quantum/Lift.lean` and `LiftMain.lean`.

**Scope.** As in `thm:adaptive`, the signers' PRF is a random oracle that takes
*classical* queries only, although a real quantum forger could evaluate it in superposition. `QuantumStatic.lean` has no
such restriction, and also covers batches and the compact form, but only for static corruption. Calls to the signers are
classical, and key generation and the box are ideal.
-/
namespace Faest
open Prog hiding pure bind

/-- As `probWith`: the probability of the output `true` when the hash is the fixed function `H`. -/
def qProbWith {m d : Nat} (H : Query → BitVec m) (p : QProg (RO m) m d Bool) : Rat :=
  ((p.weight (qinit d)).lift (S := RO m) (S' := Sig.empty) fun q => .pure (H q)).expect id

/-- Answer the classical calls by `h`, and pass on the queries in superposition unchanged. -/
abbrev QProg.against {S S' : Sig} {m d : Nat} {α σ : Type} (p : QProg S m d α)
    (h : (q : S.Q) → σ → Prog S' (S.R q × σ)) (s : σ) : QProg S' m d (α × σ) := p.simulate h (fun _ _ => none) s

/-- `P` holds of the output on every path. -/
def QProg.Always {S : Sig} {m d : Nat} {α : Type} (P : α → Prop) : QProg S m d α → Prop
  | .pure a => P a
  | .unif _ k => ∀ i, Always P (k i)
  | .query _ k => ∀ r, Always P (k r)
  | .measure _ k => ∀ r, Always P (k r)
  | .gate _ _ k | .qquery _ _ _ k => Always P k

namespace Group
variable (G : Group)

structure QuantumForger (G : Group) where
  d : Nat
  run : PK G.C.P → QProg G.Api G.C.P.M d (Bits × List Bits)

/-- As `Bounded`. `q.hash` counts classical queries and those in superposition. -/
def QuantumBounded (A : G.QuantumForger) (q : Budget) : Prop :=
  ∀ pk, (∀ t, (A.run pk).AtMost (Call.isRO t) (·.tag = t) (q.hash t)) ∧
    let calls p n := (A.run pk).AtMost p (fun _ => false) n
    calls Call.isPrf q.prf ∧ calls Call.isSign q.sign ∧ calls Call.isPresign q.presign ∧
      calls Call.isRound1 q.round1 ∧ calls Call.isRound2 q.round2

/-- As `play`, followed by the classical program `f`. -/
def quantumPlay {α : Type} (A : G.QuantumForger) (f : PK G.C.P → (Bits × List Bits) × State G → Prog G.C.O α) :
    QProg G.C.O G.C.P.M A.d α :=
  (QProg.ofProg G.C.keyGen).bind fun (k, pk) => (QProg.ofProg (G.deal ⟨k⟩)).bind fun share =>
  (QProg.ofProg (vec (vec (bits _) _) _)).bind fun keys =>
    ((A.run pk).against (G.oracles k pk share keys) {}).bind fun r => .ofProg (f pk r)

/-- As `game`. -/
def quantumGame (strong : Bool) (A : G.QuantumForger) : QProg G.C.O G.C.P.M A.d Bool :=
  G.quantumPlay A fun pk ((msg, σs), s) => do
    let oks ← mapList (G.C.verifyBits' pk msg) σs
    pure (G.wins (G.singleUse s) strong s msg σs oks)

/-- As `reduction`. The simulator is classical. -/
def quantumReduction (A : G.QuantumForger) : G.C.QPreForger := ⟨A.d, fun pk =>
  let simulated := (QProg.ofProg (G.deal 0)).bind fun share => (QProg.ofProg (vec (vec (bits _) _) _)).bind fun keys =>
    ((((A.run pk).against (G.outer share keys) {}).against (G.middle pk) {}).against (G.inner pk) {}).bind (.pure ·.1.1.1)
  (simulated.against G.recordIssued []).bind fun ((msg, σs), l) =>
    .pure (msg, (σs.find? (G.C.isFresh true l msg)).getD [])⟩

/-- As `collisionFinder`, with its output put to the test of `collisionGame`. -/
def quantumCollision (A : G.QuantumForger) : QProg G.C.O G.C.P.M A.d Bool :=
  G.quantumPlay A fun pk ((msg, _), s) => G.C.collisionGame do
    let mu ← G.C.digest pk msg
    let other := s.votes.find? fun v => v.msg ≠ msg ∧ v.req.mu = mu
    pure (G.C.z0 pk msg, G.C.z0 pk ((other.map (·.msg)).getD msg))

/-- The classical error, and a quantum search for a collision in `H₂⁰`. -/
def epsQuantum (q : Budget) : Rat :=
  9 * ((qReduction q .H20 + q.sign + 4 : Nat) : Rat) ^ 3 / 2 ^ (2 * G.C.P.lam) + G.epsThreshold q

end Group

/-- As `ForAllGroups`. -/
def ForAllQuantumGroups (P : (G : Group) → G.QuantumForger → Group.Budget → Prop) : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool) (n t f : Nat) (records : Bool), f < t → n < 2 ^ s.params.lam →
    let G : Group := ⟨faest s T skWithX, n, t, f, records⟩
    ∀ A q, G.QuantumBounded A q → P G A q

/-- For every fixed hash function, with the same error as for classical forgers. -/
def QThresholdToPre : Prop := ForAllQuantumGroups fun G A q =>
  ∀ (H : Query → G.C.Ans) (strong : Bool),
    qProbWith H (G.quantumGame strong A) ≤ qProbWith H (G.C.qPreGame strong (G.quantumReduction A))
      + qProbWith H (G.quantumCollision A) + G.epsThreshold q

/-- In the quantum random oracle model, where the box calls the oracle. -/
def QThresholdToPreROM : Prop := ForAllQuantumGroups fun G A q => ∀ strong,
  probQROM (G.quantumGame strong A) ≤ probQROM (G.C.qPreGame strong (G.quantumReduction A)) + G.epsQuantum q

def QThresholdResources : Prop := ForAllQuantumGroups fun G A q =>
  (∀ Q, (∀ tag, Group.qReduction q tag ≤ Q) → G.C.QPreBounded (G.quantumReduction A) Q q.sign q.presign) ∧
  (G.quantumCollision A).AtMost (fun x : Query => x.tag = .H20) (·.tag = .H20) (Group.qReduction q .H20 + q.sign + 3)

/-- As `SingleUseDigests`. -/
def QSingleUseDigests : Prop := ∀ (G : Group) (A : G.QuantumForger), G.f < G.t →
  (G.quantumPlay A fun _ r => .pure r.2).Always fun s => (∀ sid, G.Coordinated (·.req.mu) s sid) → G.singleUse s = true

/-- Existential and strong unforgeability of a key that is used only through the protocol. `Q` bounds the queries
to each hash function; for `H₂⁰` it includes the calls of the two rounds. -/
def QThresholdUnforgeable : Prop := ForAllQuantumGroups fun G A q =>
  G.C.TablesOK → G.C.WtreeInjective → q.sign = 0 → q.presign ≤ 2 ^ 64 →
  ∀ strong Q, (∀ tag, Group.qReduction q tag ≤ Q) →
    probQROM (G.quantumGame strong A) ≤ G.C.qPreBound strong (G.quantumReduction A) Q q.presign + G.epsQuantum q ∧
    probQROM (G.quantumGame strong A) ≤ G.C.qPreBoundPRP strong (G.quantumReduction A) Q q.presign + G.epsQuantum q

/-- On classical forgers these are the classical game, reduction and collision finder. -/
def QThresholdExtends : Prop :=
  (∀ (m : Nat) (p : Prog (RO m) Bool), probQROM (d := 1) (.ofProg p) = probROM p ∧
    ∀ H, qProbWith (d := 1) H (.ofProg p) = probWith H p) ∧
  ∀ (G : Group) (A : G.Forger),
    let B : G.QuantumForger := ⟨1, fun pk => .ofProg (A pk)⟩
    (∀ strong, G.quantumGame strong B = .ofProg (G.game strong A)) ∧
    (∀ pk, (G.quantumReduction B).run pk = .ofProg (G.reduction A pk)) ∧
    G.quantumCollision B = .ofProg (G.C.collisionGame (G.collisionFinder A)) ∧
    ∀ q, G.Bounded A q → G.QuantumBounded B q

end Faest
