import Potluck.Spec.QuantumProbe
import Potluck.Spec.Marked
/-!
# FAEST′ is unforgeable with presignatures, in the quantum random oracle model

The propositions are proved in `Potluck/Quantum/Main.lean` and `Resources.lean`. They are about a key that is used only
through presignatures; `QuantumSign.lean` adds ordinary signatures. The quantum model and the assumption games `advQPrg`, `advQTree`, `advQPRP`, `advQInj` and
`advQSPR` are the ones used for FAEST v3; the headers of `Faest/Spec/QStatement.lean` and `QSUF.lean` say how to
read them. v3's assumption on guessing `c₁` is not needed. Besides `TablesOK`, the tables must have
`WtreeInjective`.

Running time is not formalised. Each reduction gets the quantum random oracle for free and does the classical work
of about `qp` signatures. For each hash query it looks up a table of about `qp / p_adm` entries, which is cheap only
with quantum-accessible memory. For each query to `H₅`, `pkAdv` also tests up to six keys and runs the prover, twice
as a reversible circuit. `prpAdv` adds one qubit and two gates to the forger.
-/
namespace Faest
namespace Quantum
variable (C : Ctx) (strong : Bool) (A : C.QPreForger) (q qp : Nat)

/-- The distinguisher for marked key number `J` of presignature `j`, in Game 1 or (`fresh`) Game 2. -/
def prpAdv (fresh : Bool) (j J : Nat) : QProg C.QPrpSig C.P.M (A.d + A.d) Bool :=
  (QProg.ofProg C.keyGen).bind fun (k, pk) => (QProg.ofProg (C.markedPresig J k pk)).bind fun x =>
    (test C fresh A qp j k pk x).lift (S := C.O) C.prpRO

/-- `2 · qp · nMarked` advantages against AES as a PRP, with `nMarked ≤ 207`. Each is at most the additive advantage. -/
def prpSum : Rat :=
  Ctx.sumTo qp fun j => Ctx.sumTo C.nMarked fun J =>
    C.advQPRP (1 / 2 ^ 14) (prpAdv C A qp false j J) + C.advQPRP (1 / 2 ^ 14) (prpAdv C A qp true j J)

/-- The public key is pseudorandom; leaf commitments are almost injective (FAEST-EM only); the PRG resists second
preimages (strong unforgeability only). -/
noncomputable def keyTerms : Rat :=
  C.advQPrg (1 / 2 ^ 10) (pkAdv C strong A qp) + (if C.P.em then C.advQInj (injAdv C strong A qp) else 0)
    + (if strong then C.advQSPR (sprAdv C A qp) else 0)

def stat : Rat := 16 * C.P.tau * (((q : Rat) + 3 * C.P.tau) ^ 2 + qp) / 2 ^ C.P.lam

end Quantum

namespace Ctx
variable (C : Ctx) (strong : Bool) (A : C.QPreForger) (q qp : Nat)

/-- The factor `44 λ` comes from isolating a key with a pairwise independent function. The paper states the same factor,
although its proof uses a random function and gets `27 λ`. No other term is larger than the paper's (see `QPrePaperForm`). -/
noncomputable def qPreBound : Rat :=
  44 * C.P.lam * (Quantum.keyTerms C strong A qp + Quantum.stat C q qp)
    + 2 * C.advQTree (1 / 2 ^ 10) (Quantum.treeAdv C strong A qp) + 9 * Quantum.prpSum C A qp

/-- The same with `nh · τ · qp` additive PRP advantages in the place of the assumption on the tree (`nh ≤ 18`). -/
noncomputable def qPreBoundPRP : Rat :=
  44 * C.P.lam * (Quantum.keyTerms C strong A qp + Quantum.stat C q qp)
    + 3 * (sumTo C.nh fun l => sumTo (C.P.tau * qp) fun J =>
        C.advQPRP 0 (C.qPrpAdv (C.qMuAdv (Quantum.treeAdv C strong A qp) l) J))
    + 9 * Quantum.prpSum C A qp

end Ctx

/-- Quantify over the twelve parameter sets, tables, existential or strong unforgeability, and quantum forgers with
`q` queries to each hash function, `qp ≤ 2^64` presignatures and no ordinary signatures. -/
def ForAllQPre (P : (C : Ctx) → Bool → C.QPreForger → (q qp : Nat) → Prop) : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX strong : Bool),
    let C := faest s T skWithX
    C.TablesOK → C.WtreeInjective → ∀ A q qp, C.QPreBounded A q 0 qp → qp ≤ 2 ^ 64 → P C strong A q qp

def QPreUnforgeable : Prop := ForAllQPre fun C strong A q qp =>
  probQROM (C.qPreGame strong A) ≤ C.qPreBound strong A q qp

def QPreUnforgeablePRP : Prop := ForAllQPre fun C strong A q qp =>
  probQROM (C.qPreGame strong A) ≤ C.qPreBoundPRP strong A q qp

/-- The form that the paper prints, with `ε` a bound on every PRP advantage. -/
def QPrePaperForm : Prop := ForAllQPre fun C strong A q qp => ∀ ε : Rat,
  (∀ l J, C.advQPRP 0 (C.qPrpAdv (C.qMuAdv (Quantum.treeAdv C strong A qp) l) J) ≤ ε) →
  (∀ fresh j J, C.advQPRP (1 / 2 ^ 14) (Quantum.prpAdv C A qp fresh j J) ≤ ε) →
  probQROM (C.qPreGame strong A) ≤ 44 * C.P.lam * (Quantum.keyTerms C strong A qp + Quantum.stat C q qp)
    + 20 * (C.P.Topen + 3 * C.P.tau) * qp * ε

/-- Oracle calls of the reductions. None makes more queries in superposition than the forger. The `2^32` is the
worst case of a real grinding loop, which the test runs classically in Game 1. -/
def QPreResources : Prop := ForAllQPre fun C strong A q qp =>
  let h (_ : Tag) := q + 2 ^ 11 * (qp + 2)
  let qq (_ : Tag) := q
  let tag (t : Tag) (x : Query) : Bool := x.tag = t
  let B := Quantum.treeAdv C strong A qp
  B.AtMost C.isTree (fun _ => false) qp ∧ B.AtMost C.isWideTree (fun _ => false) 0 ∧ QCounts Ctx.isTreeRO h qq B ∧
  (∀ l J, (C.qPrpAdv (C.qMuAdv B l) J).AtMost Ctx.QPrpQ.isPrp (fun _ => false) C.muBlocks ∧
    QCounts isPrpRO (fun t => h t + 2 * qp) qq (C.qPrpAdv (C.qMuAdv B l) J)) ∧
  (∀ pk, QCounts tag h qq (Quantum.pkAdv C strong A qp pk)) ∧ QCounts tag h qq (Quantum.injAdv C strong A qp) ∧
  (Quantum.sprAdv C A qp).AtMost C.isSprNew (fun _ => false) qp ∧ QCounts Ctx.sprTag h qq (Quantum.sprAdv C A qp) ∧
  C.nMarked ≤ 207 ∧ 18 * C.nMarked ≤ 17 * (C.P.Topen + 3 * C.P.tau) ∧
  ∀ fresh j J, (Quantum.prpAdv C A qp fresh j J).AtMost Ctx.QPrpQ.isPrp (fun _ => false) 32 ∧
    QCounts isPrpRO (fun t => h t + if t = .H23 then 2 ^ 32 * qp else 0) qq (Quantum.prpAdv C A qp fresh j J)

/-! ## The statements are not vacuous -/

/-- On classical forgers the quantum game is the classical game. -/
def QPreExtends : Prop :=
  ∀ (C : Ctx) (strong : Bool) (A : C.PreForger) (q qs qp : Nat),
    let B : C.QPreForger := ⟨1, fun pk => .ofProg (A pk)⟩
    probQROM (C.qPreGame strong B) = probROM (C.preGame strong A) ∧
      (C.PreBounded A (fun _ => q) qs qp → C.QPreBounded B q qs qp)

/-! ## What the bound gives -/

/-- The paper's figures for `thm:qrom`, which starts from single-key security of AES, in its heuristic cost model: `2^20`
presignatures and `q = 2^44, 2^76, 2^108`, or `2^32` presignatures and six bits less. `Tight.Numbers` has the figures
under the assumption on many trees. The hypotheses, which are not proved, say that no reduction beats generic
search with `2^22` classical cipher calls per presignature and `q` quantum ones (`32 q` for the key terms). So `q` must
also bound the forger's cipher calls, and lookups and the reversible prover are not charged. -/
def QPreNumbers : Prop := ForAllQPre fun C strong A q qp =>
  let generic (p : Rat) : Rat := (64 * p ^ 2 + 8 * (2 ^ 22 * qp)) / 2 ^ C.P.lam
  (qp, q) ∈ [(2 ^ 20, 2 ^ (C.P.lam / 2 - 20)), (2 ^ 32, 2 ^ (C.P.lam / 2 - 26))] →
  Quantum.keyTerms C strong A qp ≤ generic (32 * q) →
  (∀ l J, C.advQPRP 0 (C.qPrpAdv (C.qMuAdv (Quantum.treeAdv C strong A qp) l) J) ≤ generic q) →
  (∀ fresh j J, C.advQPRP (1 / 2 ^ 14) (Quantum.prpAdv C A qp fresh j J) ≤ generic q) →
  probQROM (C.qPreGame strong A) ≤ 1 / 2

end Faest
