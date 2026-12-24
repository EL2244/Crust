import Potluck.Spec.TightTests
import Potluck.Spec.QuantumSign
import Potluck.Spec.QuantumStatic
/-!
# A quantum bound whose loss is logarithmic in the number of presignatures

The paper's `thm:qrom-tight`, proved in `Potluck/Tight`. The game, the assumptions, `keyTerms` and `stat` are those of
`QuantumStatement.lean`, whose header applies. The bound has no sum of PRP advantages. In return:
* the assumption on the tree is used with `η = 0`, so its advantage includes the birthday term for AES blocks. For `2^64`
  trees and an ideal cipher this is below `2^-45` if the trees come before the quantum calls (`prop:tree-qicm`, on paper),
  and `QIdealTreeZero` has `2^-23` (`λ = 128`) or `2^-38` in any order;
* the tables must also have `ModuliIrreducible`;
* the forger's gates must be `Unitary`, as those of a quantum circuit are (rational orthogonal matrices are dense in the
  real ones). `QProg` also allows gates that abort the whole experiment, after which a test could not measure its qubit.

Running time is not formalised. For each presignature a test also solves `4 λ` linear equations over F₂, and it looks up
each hash query in tables of the presignatures, which is cheap only with quantum-accessible memory.
-/
namespace Faest
namespace Tight
variable (C : Ctx) (strong : Bool) (A : C.QPreForger) (q qp K : Nat) (α : Rat)

/-- Tests 1 and 3, and Test 2 with the opposite output. -/
def tests (fresh : Bool) (level : Nat) : List (QProg C.TreeSig C.P.M (A.d + A.d) Bool) :=
  [tester C A qp fresh level false false, tester C A qp fresh level true true,
    (tester C A qp fresh level true false).bind fun b => .pure (!b)]

/-- None of the `6 K + 8` distinguishers for the tree has an advantage above `α`. -/
def TreeHides : Prop :=
  C.advQTree 0 (Quantum.treeAdv C strong A qp) ≤ α ∧ C.advQTree 0 (clashAdv C qp) ≤ α ∧
    ∀ fresh, ∀ level ≤ K, ∀ B ∈ tests C A qp fresh level, C.advQTree 0 B ≤ α

noncomputable def bound : Rat :=
  44 * C.P.lam * (Quantum.keyTerms C strong A qp + Quantum.stat C q qp) + 20 * ((K : Rat) + 3) ^ 2 * α

/-- The theorem, for a key that is used only through presignatures. -/
def Unforgeable : Prop := ForAllQPre fun C strong A q qp => C.ModuliIrreducible → (∀ pk, (A.run pk).Unitary) →
  ∀ K ≤ 64, qp ≤ 2 ^ K → ∀ α, TreeHides C strong A qp K α → probQROM (C.qPreGame strong A) ≤ bound C strong A q qp K α

/-- As `tester`, with ordinary signatures made by the test's own key. -/
def signTester (fresh : Bool) (level : Nat) (decoys onDecoy : Bool) : QProg C.TreeSig C.P.M (A.d + A.d) Bool :=
  (QProg.ofProg C.keyGen).bind fun kp => (QProg.ofProg (Prog.vec (card C fresh level decoys kp.1 kp.2) qp)).bind fun cs =>
    (runOn C onDecoy (Quantum.Sign.withSigner C strong A kp.1) kp.2 cs.toList).lift (Quantum.treeRO C)

def signTests (fresh : Bool) (level : Nat) : List (QProg C.TreeSig C.P.M (A.d + A.d) Bool) :=
  [signTester C strong A qp fresh level false false, signTester C strong A qp fresh level true true,
    (signTester C strong A qp fresh level true false).bind fun b => .pure (!b)]

/-- None of these `6 K + 7` distinguishers for the tree has an advantage above `α`. -/
def TreeHidesSigning : Prop :=
  C.advQTree 0 (clashAdv C qp) ≤ α ∧ ∀ fresh, ∀ level ≤ K, ∀ B ∈ signTests C strong A qp fresh level, C.advQTree 0 B ≤ α

/-- The paper's `ε_pre`, and a term for finding a decoy in which each step of the signer's grinding loops counts as a query. -/
def epsPre (qs : Nat) : Rat := 20 * ((K : Rat) + 3) ^ 2 * α + 2 ^ 24 * ((q : Rat) + 2 ^ 32 * qs + 1) ^ 2 / 2 ^ (2 * C.P.lam)

open Quantum.Sign in
/-- With ordinary signatures: the bounds of `QSignRandomised` and `QSignChosen`, with `epsPre` for the PRP term. -/
def WithSigning : Prop := ForAllQSign fun C strong A q qs qp => C.ModuliIrreducible → (∀ pk, (A.run pk).Unitary) →
  ∀ K ≤ 64, qp ≤ 2 ^ K → ∀ α q3 r, Seeks C A q3 →
  (let R := remembered C (randomised C A)
   let B := withoutSign C qp R
   TreeHidesSigning C strong R qp K α → ∀ qrep t, Repeats C A qrep → Root C q r → 0 < t → ∀ E ∈ treeTerms C strong B (qp + qs),
    probQROM (C.qPreGame strong (randomised C A)) ≤ 2 * epsRandomised C strong B q q3 qrep qs (qp + qs) E r t + epsPre C q K α qs) ∧
  (let R := remembered C A
   let B := withoutSign C qp (watched C R)
   TreeHidesSigning C strong R qp K α → Root C (q + 2 ^ 32) r → ∀ E ∈ treeTerms C strong B (qp + qs),
    probQROM (C.qPreGame strong A) ≤ 2 * epsChosen C strong B q q3 qs (qp + qs) E r + epsPre C q K α qs)

open Static in
/-- The threshold protocol, as in `Static.QUnforgeable`: the box and key generation are ideal. -/
def Threshold : Prop := ForAllQuantumSetups fun G E A q =>
  G.C.TablesOK → G.C.WtreeInjective → G.C.ModuliIrreducible → (∀ pk shares, (A.run pk shares).Unitary) → q.sign = 0 →
  ∀ K ≤ 64, q.presign ≤ 2 ^ K → ∀ F strong Q α, (∀ tag, qReduction q tag ≤ Q) →
  let B := quantumReduction E A
  TreeHides G.C strong B q.presign K α → probQROM (quantumGame E F strong A) ≤
    bound G.C strong B Q q.presign K α + (qAdvPrf probQROM F (quantumExperiment E strong A) + epsQuantum G q)

/-- At most `qp` trees, each for an admissible challenge, and at most `q` queries in superposition to each hash. The
`2^32` is the worst case of a real grinding loop. -/
def Frugal {d : Nat} (B : QProg C.TreeSig C.P.M d Bool) : Prop :=
  B.AtMost C.isTree (fun _ => false) qp ∧ B.AtMost C.isWideTree (fun _ => false) 0 ∧
    QCounts Ctx.isTreeRO (fun t => 2 * q + 2 ^ 11 * qp + if t = .H23 then 2 ^ 32 * qp else 0) (fun _ => q) B

/-- Oracle calls of the tests and of `clashAdv`. `QPreResources` has those of the other reductions. -/
def Resources : Prop := ForAllQPre fun C _ A q qp =>
  Frugal C 0 qp (clashAdv C qp) ∧ ∀ fresh level, ∀ B ∈ tests C A qp fresh level, Frugal C q qp B

open Quantum.Sign in
/-- Oracle calls of the tests with a signer. `Resources` has those of `clashAdv`, and `QSignResources` those of the other
reductions. -/
def SignResources : Prop := ForAllQSign fun C strong A q qs qp =>
  ∀ R ∈ [remembered C (randomised C A), remembered C A], ∀ fresh level, ∀ B ∈ signTests C strong R qp fresh level,
    B.AtMost C.isTree (fun _ => false) qp ∧ B.AtMost C.isWideTree (fun _ => false) 0 ∧
      QCounts Ctx.isTreeRO (fun t => 2 * q + 2 ^ 12 * (qp + qs) + if t = .H23 then 2 ^ 33 * (qp + qs) else 0) (fun _ => q) B

/-- A heuristic like that of `QPreNumbers`, which is not proved, for a forger with `q` quantum cipher calls and `q` queries
to `H₅`. No reduction beats generic search for one key, however many trees it sees, apart from the birthday term. The key
terms get `16 q` or `30 q` quantum cipher calls (`32 q` there), as `pkAdv` evaluates the one-way function, of one or two
blocks, up to 14 times for each query. Lookups and the reversible prover are not charged, and the `2^86` cipher calls for
the presignatures count as classical. `TightIdeal.lean` has the figures at the value for the tree that is proved for an
ideal cipher. -/
def Generic : Prop :=
  let generic (p : Rat) : Rat := (64 * p ^ 2 + 8 * 2 ^ 86) / 2 ^ C.P.lam
  Quantum.keyTerms C strong A qp ≤ generic ((if C.P.lam = 128 then 16 else 30) * q) ∧
    TreeHides C strong A qp 64 (generic q + 1 / 2 ^ 45)

/-- The single signer: at most 1/2 at `q = 2^50, 2^81, 2^112`, for up to `2^64` presignatures. The 51 and 113 of
`tab:qrom-tight` do not follow, because the paper's reduction tests fewer keys than `pkAdv`. -/
def Numbers : Prop := ForAllQPre fun C strong A q qp => C.ModuliIrreducible → (∀ pk, (A.run pk).Unitary) →
  (C.P.lam, q) ∈ [(128, 2 ^ 50), (192, 2 ^ 81), (256, 2 ^ 112)] → Generic C strong A q qp →
  probQROM (C.qPreGame strong A) ≤ 1 / 2

open Quantum.Sign in
/-- With `N` signatures and presignatures in all, under the heuristic of `QSignNumbers`: at most 1/2 for randomised signing
of distinct messages at `q = 2^50, 2^81, 2^112`, and for chosen `ρ` at `q = 2^25, 2^53, 2^74`. The tests sign while the
forger runs, so their `2^22` cipher calls for each ordinary signature count as quantum. This allows `2^m` ordinary
signatures, for `m = 28, 56, 64`. -/
def SignNumbers : Prop := ForAllQSign fun C strong A q qs qp => C.ModuliIrreducible → (∀ pk, (A.run pk).Unitary) →
  ∀ N m, qp + qs ≤ N → qs ≤ 2 ^ m → (C.P.lam, m) ∈ [(128, 28), (192, 56), (256, 64)] →
  let α := generic C N (q + 2 ^ 22 * 2 ^ m) + 1 / 2 ^ 45
  (let R := remembered C (randomised C A)
   (C.P.lam, N, q) ∈ [(128, 2 ^ 64, 2 ^ 50), (192, 2 ^ 64, 2 ^ 81), (256, 2 ^ 64, 2 ^ 112)] → Repeats C A 1 →
    GenericTree C strong (withoutSign C qp R) (qp + qs) false N q → TreeHidesSigning C strong R qp 64 α →
    probQROM (C.qPreGame strong (randomised C A)) ≤ 1 / 2) ∧
  (let R := remembered C A
   (C.P.lam, N, q) ∈ [(128, 2 ^ 32, 2 ^ 33), (128, 2 ^ 64, 2 ^ 25), (192, 2 ^ 64, 2 ^ 53), (256, 2 ^ 64, 2 ^ 74)] →
    GenericTree C strong (withoutSign C qp (watched C R)) (qp + qs) true N q →
    TreeHidesSigning C strong R qp 64 α → probQROM (C.qPreGame strong A) ≤ 1 / 2)

open Static in
/-- The protocol: the same figures `h`, with `n` sessions, key checks and calls of each round, and a PRF advantage of at most
1/32. Each session and call costs the reduction a hash query, so `n` is only `2^50` for `λ = 128`. Round 2 shows the
counter, so a signature costs the forger no search, only a digest and, with a sketch, an IV. The reduction also expands each
opened tree while the forger runs, as does a coordinator that decodes a sketch, and the heuristic counts those cipher calls
as classical too. -/
def ThresholdNumbers : Prop := ForAllQuantumSetups fun G E A q => ∀ F strong (h n : Nat),
  G.C.TablesOK → G.C.WtreeInjective → G.C.ModuliIrreducible → (∀ pk shares, (A.run pk shares).Unitary) →
  q = { hash := fun _ => h, sign := 0, check := n, presign := n, round1 := n, round2 := n } →
  (G.C.P.lam, h, n) ∈ [(128, 2 ^ 50, 2 ^ 50), (192, 2 ^ 81, 2 ^ 64), (256, 2 ^ 112, 2 ^ 64)] →
  qAdvPrf probQROM F (quantumExperiment E strong A) ≤ 1 / 32 → Generic G.C strong (quantumReduction E A) h n →
  probQROM (quantumGame E F strong A) ≤ 1 / 2

end Tight
end Faest
