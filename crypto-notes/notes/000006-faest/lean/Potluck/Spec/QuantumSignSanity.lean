import Potluck.Spec.QuantumSanity
import Faest.Spec.IdealCipher
/-!
# The quantum statements on ordinary signatures are not vacuous

The games of `QuantumSign.lean` contain the textbook ones, the hypotheses of its figures hold together, and its
reductions are needed and do not win on their own. The proofs are in `Potluck/Quantum`: `SignTextbook`, `SignWitness`,
`SignIdle`, `SignMemo`, `SignSeek` and `SignLeafIdeal`.
-/
namespace Faest.Quantum.Sanity
open Prog hiding pure bind
open Checks (AllSets cmaOracles cmaGame ofCmaQuery)
open Sign

/-! ## The games -/

/-- `Checks.cmaGame` for a quantum forger: the same signing oracle and the same winning condition. -/
def qCmaGame (C : Ctx) (strong det : Bool) (A : C.QForger) : QProg C.O C.P.M A.d Bool :=
  (QProg.ofProg C.keyGen).bind fun (k, pk) =>
  ((A.run pk).simulate (cmaOracles C det k pk) (fun _ _ => none) []).bind fun ((msg, σ), signed) => .ofProg do
    let ok ← C.verifyBits' pk msg σ
    pure (ok && if strong then !signed.contains (msg, some σ) else !(signed.map (·.1)).contains msg)

def ofQCma (C : Ctx) (det : Bool) (A : C.QForger) : C.QPreForger := ⟨A.d, fun pk => (A.run pk).lift (ofCmaQuery C det)⟩

/-- With `qp = 0`, `QSignChosen` covers the textbook game with `ρ = 0` and `QSignRandomised` the one with uniform `ρ`.
The budgets carry over, and on classical forgers the game is the classical one. -/
def QTextbook : Prop := ∀ (C : Ctx) (strong : Bool),
  (∀ A : C.QForger,
    let B := ofQCma C true A
    probQROM (qCmaGame C strong true A) = probQROM (C.qPreGame strong B) ∧
    probQROM (qCmaGame C strong false A) = probQROM (C.qPreGame strong (Sign.randomised C B)) ∧
    (∀ q qs, C.QBounded A q qs → Sign.Seeks C B (q .H3) ∧ ∀ n, (∀ t, q t ≤ n) → C.QPreBounded B n qs 0) ∧
    ∀ qrep, C.QRepeats A qrep → Sign.Repeats C B qrep) ∧
  ∀ det (A : C.WForger), probQROM (qCmaGame C strong det ⟨1, fun pk => .ofProg (A pk)⟩) = probROM (cmaGame C strong det A)

/-- Ask for a signature, and forge with the key `find pk` only if it verifies. -/
def checker (C : Ctx) (find : PK C.P → C.Key) : C.QForger := ⟨1, fun pk => .ofProg do
  let ro {α : Type} (p : Prog C.O α) : Prog C.WSig α := p.lift (S := C.O) fun q => ask (S := C.WSig) (.ro q)
  let σ : Option Bits ← ask (S := C.WSig) (.sign [])
  if ← ro (C.verifyBits' pk [] (σ.getD [])) then
    pure ([false], ((← ro (C.sign' (find pk) pk [false] 0)).map Signature.toBits).getD [])
  else pure ([], [])⟩

/-- Output the signature that the oracle gave. -/
def replayer (C : Ctx) : C.QForger := ⟨1, fun _ => .query (.sign []) fun σ : Option Bits => .pure ([], σ.getD [])⟩

/-- The signing oracle answers with valid signatures, and its answers do not count as forgeries. -/
def SignerAnswers : Prop := AllSets fun C => ∃ find, ∀ strong det,
  1 - 2 * (1 / 2) ^ 4096 ≤ probQROM (qCmaGame C strong det (checker C find)) ∧
    probQROM (qCmaGame C strong det (replayer C)) = 0

/-! ## The hypotheses and the reductions -/

/-- The challenge in the output always fails the verifier's check of the grinding bits. -/
def Idle {C : Ctx} (A : C.QPreForger) : Prop :=
  ∀ pk, (A.run pk).Always fun r => C.grindOk (Signature.read C.P r.2).ch3 = false

/-- Every term for the key and the tree is zero. -/
def Harmless (C : Ctx) (strong : Bool) (B : C.QPreForger) (n : Nat) : Prop :=
  keyTerms C strong B n = 0 ∧ (∀ E ∈ treeTerms C strong B n, E = 0) ∧
    ∀ l J, C.advQPRP 0 (C.qPrpAdv (C.qMuAdv (treeAdv C strong B n) l) J) = 0

/-- The reductions do not win on their own. For `watched`, the forger is classical and does not ask `H₃`. -/
def IdleReductions : Prop := AllSets fun C => ∀ strong (A : C.QPreForger) qp n, Idle A →
  Harmless C strong (withoutSign C qp (remembered C (randomised C A))) n ∧
  (0 < A.d → (∀ pk, (A.run pk).AtMost (Ctx.PreQ.isRO .H3) (fun _ => true) 0) →
    Harmless C strong (withoutSign C qp (watched C (remembered C A))) n)

/-- Ask for signatures on `n` distinct messages, and give up. -/
def asks (C : Ctx) : Nat → QProg C.PreSig C.P.M 1 (Bits × Bits)
  | 0 => .pure ([], { Signature.read C.P [] with ch3 := -1 }.toBits)
  | n + 1 => .query (.sign (List.replicate n false) 0) fun _ => asks C n

def busy (C : Ctx) (n : Nat) : C.QPreForger := ⟨1, fun _ => asks C n⟩

/-- The hypotheses of `QSignNumbers`, `QSignNumbersPRP` and `Tight.SignNumbers` at `qp = 0` hold together
for a forger that makes exactly `n ≤ 2^64` signing calls, given only the value of `ε_leaf`. -/
def SignWitness : Prop := AllSets fun C => C.WtreeInjective → ∀ strong, ∀ n ≤ 2 ^ 64, ∀ q N,
  let A := busy C n
  let R := remembered C (randomised C A)
  let R' := remembered C A
  C.QPreBounded A q n 0 ∧ Seeks C A 0 ∧ Repeats C A 1 ∧ (∀ pk, (A.run pk).Unitary) ∧
  (0 < n → ¬ C.QPreBounded A q (n - 1) 0 ∧ ¬ Repeats C A 0) ∧
  (∀ K, Tight.TreeHidesSigning C strong R 0 K 0 ∧ Tight.TreeHidesSigning C strong R' 0 K 0) ∧
  (leafClash C ≤ 2 ^ 5 / 2 ^ C.P.lam →
    GenericTree C strong (withoutSign C 0 R) n false N q ∧ GenericPRP C strong (withoutSign C 0 R) n false N q ∧
    GenericTree C strong (withoutSign C 0 (watched C R')) n true N q ∧ GenericPRP C strong (withoutSign C 0 (watched C R')) n true N q)

/-- `watched` does not search: it leaves alone a forger whose queries to `H₃` never hold a valid key. -/
def WatchIdle : Prop := ∀ (C : Ctx) strong (A : C.QPreForger),
  let holds (pk : PK C.P) (x : Query) : Bool := x.tag = .H3 && C.validKey pk (keyIn C x)
  (∀ pk, (A.run pk).AtMost (fun q : C.PreQ => match q with | .ro x => holds pk x | _ => false) (holds pk) 0) →
  probQROM (C.qPreGame strong (watched C A)) = probQROM (C.qPreGame strong A)

/-! ## What the bounds need -/

/-- Without `remembered`, `QSignChosen` is false for the sets that are not FAEST-EM. The forger asks twice for the same
signature and forges only if it gets the same answer. It wins the game, and loses against fresh presignatures. -/
def MemoryNeeded : Prop := AllSets fun C => C.P.em = false →
  ∃ A q r, C.QPreBounded A q 2 0 ∧ Seeks C A q ∧ Root C (q + 2 ^ 32) r ∧
    let B := withoutSign C 0 (watched C A)
    epsChosen C false B q q 2 2 (C.advQTree (1 / 2 ^ 10) (treeAdv C false B 2)) r + 9 / 10 < probQROM (C.qPreGame false A)

/-- Without `watched` in `QSignChosen`, or without `randomised` in `QSignRandomised`, the bounds are small for a forger
that wins whenever `find` returns the signer's key: it forges only if the IV of a signature comes from `H₃` at that key.
For the best `find` this probability is a property of AES, 0.7 or more if the one-way function is a random function. -/
def WatchNeeded : Prop := AllSets fun C => C.P.em = false → ∀ find : PK C.P → C.Key,
  ∃ A q r, C.QPreBounded A q 1 0 ∧ Seeks C A q ∧ Repeats C A 1 ∧ Root C (q + 2 ^ 32) r ∧ Root C q r ∧
    let B := withoutSign C 0 (remembered C A)
    let E := C.advQTree (1 / 2 ^ 10) (treeAdv C false B 1)
    epsChosen C false B q q 1 1 E r ≤ 1 / 2 ^ 4 ∧ epsRandomised C false B q q 1 1 1 E r 1 ≤ 1 / 2 ^ 30 ∧
      (C.keyGen.bind fun kp => .pure (find kp.2 == kp.1)).prob - 2 * (1 / 2) ^ 4096 ≤ probQROM (C.qPreGame false A)

/-- The value `ε_leaf ≤ 2^(5-λ)` of `Sign.Generic` holds on average over an ideal cipher. -/
def IdealLeaf : Prop := ForSets fun _ C => icm (fun E => Sign.leafClash (C.withE E)) ≤ 2 ^ 5 / 2 ^ C.P.lam

end Faest.Quantum.Sanity
