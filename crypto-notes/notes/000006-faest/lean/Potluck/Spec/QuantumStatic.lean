import Potluck.Spec.QuantumThreshold
import Potluck.Spec.StaticStatement
/-!
# The protocol with batches and its optimisations, against quantum forgers with static corruptions

The game and the reductions are those of `StaticGame.lean` and `StaticReduction.lean`, for a forger that has a quantum
register and may query the hash functions of FAEST′ in superposition. The PRF is a fixed function, so the forger can
evaluate it in superposition with its own gates. Calls to the signers are classical, and key generation and the box are
ideal. The proofs are in `Potluck/Quantum/Lift*.lean`.

The header of `StaticGame.lean` lists what is not covered. Of the bounds, only `QToPre` applies to a box that an MPC protocol
can realise; in the others the box calls the random oracle. `QUnforgeable` and `QNumbers` need `TablesOK` and
`WtreeInjective`.
-/
namespace Faest.Static
open Prog hiding pure bind
variable {G : Group} {d : Nat} {α : Type} (E : Setup G)

structure QuantumForger (G : Group) where
  d : Nat
  run : PK G.C.P → (G.Party → Option G.Triple) → QProg (Api G) G.C.P.M d (Bits × List Bits)

/-- As `Bounded`. `q.hash` counts classical queries and those in superposition. -/
def QuantumBounded (A : QuantumForger G) (q : Budget) : Prop :=
  ∀ pk shares, (∀ t, (A.run pk shares).AtMost (Call.isRO t) (·.tag = t) (q.hash t)) ∧
    let calls p n := (A.run pk shares).AtMost p (fun _ => false) n
    calls Call.isSign q.sign ∧ calls Call.isCheck q.check ∧ calls Call.isPresign q.presign ∧
      calls Call.isRound1 q.round1 ∧ calls Call.isRound2 q.round2

def qWithPrf (F : Prf G) (D : QProg (PrfSig G) G.C.P.M d α) : QProg G.C.O G.C.P.M d α :=
  (D.against (realPrf F) []).bind (.pure ·.1)
def qWithRandom (D : QProg (PrfSig G) G.C.P.M d α) : QProg G.C.O G.C.P.M d α :=
  (D.against idealPrf ([], [])).bind (.pure ·.1)

/-- The advantage of a quantum distinguisher with classical calls to the keyed PRF. `pr` is `qProbWith H` or `probQROM`. -/
def qAdvPrf (pr : QProg G.C.O G.C.P.M d Bool → Rat) (F : Prf G) (D : QProg (PrfSig G) G.C.P.M d Bool) : Rat :=
  pr (qWithPrf F D) - pr (qWithRandom D)

/-- As `play`. -/
def quantumPlay (A : QuantumForger G) : QProg (PrfSig G) G.C.P.M A.d (PK G.C.P × (Bits × List Bits) × G.State) :=
  (QProg.ofProg G.C.keyGen).bind fun (k, pk) => (QProg.ofProg (hashing (G.C.label pk))).bind fun lbl =>
  (QProg.ofProg (G.deal ⟨k⟩)).bind fun share =>
  ((A.run pk (E.leak share)).against (oracles E k pk lbl share) {}).bind fun (out, s) =>
    .pure (pk, out, { corrupt := E.corrupt, sessions := s.sessions, votes := s.votes, signed := s.signed })

/-- As `experiment`. -/
def quantumExperiment (strong : Bool) (A : QuantumForger G) : QProg (PrfSig G) G.C.P.M A.d Bool :=
  (quantumPlay E A).bind fun (pk, (msg, σs), s) => .ofProg do
    let oks ← hashing (mapList (G.C.verifyBits' pk msg) σs)
    pure (G.wins (G.singleUse s) strong s msg σs oks)

def quantumGame (F : Prf G) (strong : Bool) (A : QuantumForger G) : QProg G.C.O G.C.P.M A.d Bool :=
  qWithPrf F (quantumExperiment E strong A)

/-- As `reduction`. The simulator is classical. -/
def quantumReduction (A : QuantumForger G) : G.C.QPreForger := ⟨A.d, fun pk =>
  (QProg.ofProg (G.deal 0)).bind fun share =>
  ((((A.run pk (E.leak share)).against (outer E pk share) {}).against (inner E pk) {}).against G.recordIssued []).bind
    fun (r, l) => .pure (r.1.1.1, (r.1.1.2.find? (G.C.isFresh true l r.1.1.1)).getD [])⟩

/-- As `collisionFinder`, with its output put to the test of `collisionGame`. -/
def quantumCollision (A : QuantumForger G) : QProg G.C.O G.C.P.M A.d Bool :=
  (qWithRandom (quantumPlay E A)).bind fun (pk, (msg, _), s) => .ofProg <| G.C.collisionGame do
    let mu ← G.C.digest pk msg
    let other := s.votes.find? fun v => v.msg ≠ msg ∧ v.req.mu = mu
    pure (G.C.z0 pk msg, G.C.z0 pk ((other.map (·.msg)).getD msg))

/-- A quantum search for a collision in `H₂⁰`, and the classical error. -/
def epsQuantum (G : Group) (q : Budget) : Rat :=
  9 * ((qReduction q .H20 + q.sign + 4 : Nat) : Rat) ^ 3 / 2 ^ (2 * G.C.P.lam)
    + ((3 * q.check + q.round2 : Nat) : Rat) / 2 ^ G.C.P.lam

/-- As `ForAllSetups`. -/
def ForAllQuantumSetups (P : (G : Group) → Setup G → QuantumForger G → Budget → Prop) : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool) (n t f : Nat) (records : Bool), n < 2 ^ s.params.lam →
    let G : Group := ⟨faest s T skWithX, n, t, f, records⟩
    ∀ E : Setup G, E.corrupt.length < t → (∀ sid, (E.code sid).Safe) → ∀ A q, QuantumBounded A q → P G E A q

/-- The bound of `Unforgeable`, for any fixed hash and PRF, for example both SHAKE. -/
def QToPre : Prop := ForAllQuantumSetups fun G E A q => ∀ (H : Query → G.C.Ans) (F : Prf G) (strong : Bool),
  qProbWith H (quantumGame E F strong A) ≤ qProbWith H (G.C.qPreGame strong (quantumReduction E A))
    + qProbWith H (quantumCollision E A) + qAdvPrf (qProbWith H) F (quantumExperiment E strong A)
    + ((3 * q.check + q.round2 : Nat) : Rat) / 2 ^ G.C.P.lam

/-- In the quantum random oracle model. The box calls the oracle, and the PRF does not. -/
def QToPreROM : Prop := ForAllQuantumSetups fun G E A q => ∀ F strong,
  probQROM (quantumGame E F strong A) ≤ probQROM (G.C.qPreGame strong (quantumReduction E A))
    + (qAdvPrf probQROM F (quantumExperiment E strong A) + epsQuantum G q)

/-- The composition with `QuantumStatement.lean`, for a key that is used only through the protocol. -/
def QUnforgeable : Prop := ForAllQuantumSetups fun G E A q =>
  G.C.TablesOK → G.C.WtreeInjective → q.sign = 0 → q.presign ≤ 2 ^ 64 → ∀ F strong Q, (∀ tag, qReduction q tag ≤ Q) →
    let rest := qAdvPrf probQROM F (quantumExperiment E strong A) + epsQuantum G q
    probQROM (quantumGame E F strong A) ≤ G.C.qPreBound strong (quantumReduction E A) Q q.presign + rest ∧
    probQROM (quantumGame E F strong A) ≤ G.C.qPreBoundPRP strong (quantumReduction E A) Q q.presign + rest

/-- The PRF distinguisher's keys and hash calls are not counted, nor the collision finder's calls to other hashes. -/
def QCosts : Prop := ForAllQuantumSetups fun G E A q =>
  (∀ Q, (∀ tag, qReduction q tag ≤ Q) → G.C.QPreBounded (quantumReduction E A) Q q.sign q.presign) ∧
  (quantumCollision E A).AtMost (fun x : Query => x.tag = .H20) (·.tag = .H20) (qReduction q .H20 + q.sign + 3) ∧
  ∀ strong, (quantumExperiment E strong A).AtMost PrfQ.isCoins (fun _ => false) (G.n * q.presign) ∧
    (quantumExperiment E strong A).AtMost PrfQ.isMask (fun _ => false) (G.n * q.round1)

/-- As `RulesGiveSingleUse`. -/
def QRulesGiveSingleUse : Prop := ∀ (G : Group) (E : Setup G) (A : QuantumForger G), E.corrupt.length < G.t →
  (quantumPlay E A).Always fun (_, _, s) => (∀ sid, G.Coordinated (·.req.mu) s sid) → G.singleUse s = true

/-- As `forges`: the game without its condition of single use. -/
def quantumForges (F : Prf G) (strong : Bool) (A : QuantumForger G) : QProg G.C.O G.C.P.M A.d Bool :=
  (qWithPrf F (quantumPlay E A)).bind fun (pk, (msg, σs), s) => .ofProg do
    let oks ← mapList (G.C.verifyBits' pk msg) σs
    pure (G.wins true strong s msg σs oks)

open Classical in
/-- As `breaksRules`. -/
noncomputable def quantumBreaksRules (F : Prf G) (A : QuantumForger G) : QProg G.C.O G.C.P.M A.d Bool :=
  (qWithPrf F (quantumPlay E A)).bind fun (_, _, s) => .pure (decide ¬ ∀ sid, G.Coordinated (·.msg) s sid)

/-- As `RulesSuffice`, for every fixed hash and in the quantum random oracle model. -/
def QRulesSuffice : Prop := ∀ (G : Group) (E : Setup G) (F : Prf G), E.corrupt.length < G.t → ∀ strong A,
  (∀ H, qProbWith H (quantumForges E F strong A) ≤
    qProbWith H (quantumGame E F strong A) + qProbWith H (quantumBreaksRules E F A)) ∧
  probQROM (quantumForges E F strong A) ≤ probQROM (quantumGame E F strong A) + probQROM (quantumBreaksRules E F A)

/-- On classical forgers these are the classical programs. (See also `QThresholdExtends`.) -/
def QSameOnClassical : Prop := ∀ (G : Group) (E : Setup G) (A : Forger G),
  let B : QuantumForger G := ⟨1, fun pk shares => .ofProg (A pk shares)⟩
  (∀ F strong, quantumGame E F strong B = .ofProg (game E F strong A)) ∧
  (∀ pk, (quantumReduction E B).run pk = .ofProg (reduction E A pk)) ∧
  quantumCollision E B = .ofProg (G.C.collisionGame (collisionFinder E A)) ∧ ∀ q, Bounded A q → QuantumBounded B q

/-- For a key used only through the protocol, the figures of `QPreNumbers`: `2^20` sessions and `p = 2^44, 2^76, 2^108`, or
`2^32` sessions and six bits less. The unproved hypotheses are those of `QPreNumbers`, with `p` quantum cipher calls (`32 h`
for the key terms), and a PRF advantage of at most 1/32. The security level is `p`, not `h`. Each hash, the key check and
each round may be called `h = 2^47, 2^79, 2^111` times on any path. The cipher calls that expand an opened tree count as
classical. -/
def QNumbers : Prop := ForAllQuantumSetups fun G E A q => ∀ F strong (qp p : Nat),
  let C := G.C
  let B := quantumReduction E A
  let h : Nat := 2 ^ (C.P.lam / 2 - 17)
  let generic (p : Rat) : Rat := (64 * p ^ 2 + 8 * (2 ^ 22 * qp)) / 2 ^ C.P.lam
  C.TablesOK → C.WtreeInjective → q = { hash := fun _ => h, sign := 0, check := h, presign := qp, round1 := h, round2 := h } →
  (qp, p) ∈ [(2 ^ 20, 2 ^ (C.P.lam / 2 - 20)), (2 ^ 32, 2 ^ (C.P.lam / 2 - 26))] →
  qAdvPrf probQROM F (quantumExperiment E strong A) ≤ 1 / 32 → Quantum.keyTerms C strong B qp ≤ generic (32 * h) →
  (∀ l J, C.advQPRP 0 (C.qPrpAdv (C.qMuAdv (Quantum.treeAdv C strong B qp) l) J) ≤ generic p) →
  (∀ fresh j J, C.advQPRP (1 / 2 ^ 14) (Quantum.prpAdv C B qp fresh j J) ≤ generic p) →
  probQROM (quantumGame E F strong A) ≤ 1 / 2

end Faest.Static
