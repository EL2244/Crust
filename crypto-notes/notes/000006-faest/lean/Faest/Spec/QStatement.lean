import Faest.Spec.QReductions
import Faest.Spec.Statement
/-! # The QROM theorems, as propositions. They are proved in `Faest/QMain.lean` and `Faest/QProof`.

The QROM is the quantum random oracle model. "The paper" is *A Security Proof for FAEST v3*.

**Scope.** Quantum forgers with superposition access to SHAKE as one random oracle (no sponge term) and
classical access to the signer; one key pair; worst-case query counts; no advice that depends on the
oracle. Complex forgers are covered on paper (`lem:rational`). Not covered: `ρ` chosen by the forger, several keys, superposition signing
queries, and the paper's other secret-`ρ` variants.

**Assumptions.** The terms `advQ…` are the advantages of explicit quantum programs built from the forger,
in games that give them the quantum oracle for free (A2*, A2, A3 use `H₄` in the game; for A1 and PRP
security removing it needs a quantum PRF or a `2q`-wise independent function). The mode chooses the
assumption on the tree only: A2* (`advQTree`), A2 (`advQMU`, loss `nh ≤ 18`) or single-key PRP security
(`advQPRP`, loss `nh · τ · qs`). In every mode A1 (`advQPrg`), A5 (`Unguessable g`) and, for FAEST-EM, A3
(`advQInj`) stay separate assumptions; there is no quantum analogue of `EufCmaAES`.
* A5 cannot be tested, and the bounds at large `qs` rest on it. For an ideal cipher its value is `2^20 / 2^λ`
  (`2^14 / 2^λ` for FAEST-EM; `IdealUnguessable`); the rows take `2^14 / 2^λ` to `2^22 / 2^λ`. For AES only
  `g = 1` is proved. With that value the bounds are void from about `2^42` signatures, and at `2^32` signatures
  they stop at `2^60` (randomised; `2^48` for `λ = 128`) and `2^27`
  (deterministic) queries.
  `QGuess.lean` restates the theorems and rows with a game in its place. The paper's derivation of A5
  from PRP security is not formalised.
* A3 is not efficiently falsifiable and fails with advice (one stored collision and Grover's search on
  `H₄`, about `2^62` queries, which `qBudget` admits at `2^64` signatures). It is meant for uniform forgers.
* Take `η = 2^-10` in the modes `tree` and `mu`. The mode `prp` needs `η` at most about `1/(32 nh τ qs)`;
  a smaller `η` strengthens the assumptions, and at such values PRP security and A1 are meant for uniform
  forgers. This mode says nothing for `λ = 128` from `2^50` signatures on (`2^49` if deterministic; `Test/Figures.lean`).

**Cost of the reductions.** Running time is not formalised. `QResources` counts oracle queries; key tests
and table sizes are read off `QReductions.lean`. The reductions simulate up to `qs` signatures
classically, which for `λ = 128` exceeds the cost of Grover's search from about `2^46` to `2^49` signatures on. So
the assumptions, except A5, must be read for adversaries with separate classical work `Tc` and quantum work
`Tq` and advantage about `(Tc + Tq²) / 2^λ`. Each superposition query looks up a table of about `qs / p_adm`
entries (`2^72` to `2^79` at `qs = 2^64`, with measured `p_adm`), which is cheap only with
quantum-accessible classical memory of that size; otherwise the time is `q · qs / p_adm` and the rows at
large `qs` are void. In the reduction to A1 each query to `H₅` tests up to six keys and runs a QuickSilver
prover, twice in a reversible circuit.

**What the bounds give.** The target is `2^(λ/2)` queries, and no row of `QConcrete` reaches it. With A5,
such memory, heuristic advantages, the modes `tree` and `mu` and `2^64` signatures, the success probability in the unrestricted games
is at most 1/2 up to `q = 2^40, 2^72, 2^104` (randomised) and `2^29, 2^54, 2^76` (deterministic), or
`2^36, 2^68, 2^100` and `2^27, 2^48, 2^70` when the reversible prover is charged. Here `q` also bounds the
forger's AES work, through the hypotheses on the advantages, and its classical hash queries: only cipher calls have two budgets.
The rows cover a forger that computes the IVs of all signatures. For one that also verifies them all, the bound is void
at `λ = 128` (`Test/Figures.lean`). For `λ = 128` the bound is never below about
`2^-26` to `2^-30`, and for deterministic signing it is about `q · 2^-30`. No attack is known that matches these losses.
With an ideal cipher in the PRG, `QLevelsIdeal` proves the rows that do not use PRP security, assuming only the value for A1. -/
namespace Faest

/-- Quantify over parameter sets, tables, both readings of `sk` in `H₃`, forgers with `q t` queries to
oracle `t` and `qs` signing queries, the form of the tree assumption, `η`, `g` and the root function. -/
def QForAll (P : (C : Ctx) → C.QForger → (Tag → Nat) → Nat → Ctx.TreeMode → (η g : Rat) → (Rat → Rat) → Prop) :
    Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    C.TablesOK → ∀ (A : C.QForger) (q : Tag → Nat) (qs : Nat), C.QBounded A q qs →
    ∀ mode, (mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128) →
    ∀ η g : Rat, 0 ≤ η → η ≤ 1 / 8 → C.Unguessable g → ∀ rt, Ctx.IsRoot rt → P C A q qs mode η g rt

/-- Randomised signing, with at most `qrep ≤ qs` signatures for each message. The second bound is the
better one when messages are signed many times. -/
def QEufCma : Prop := QForAll fun C A q qs mode η g rt => ∀ qrep : Nat, C.QRepeats A qrep →
  let ζ := 2 * q .H3 * rt (qrep / 2 ^ C.P.lam)
  let ω := C.qOmegaEuf rt q qs mode η g (C.famRand A)
  C.advQEUF A ≤ C.qEpsColl rt q qs + (ω + ζ) ^ 2 ∧
  C.advQEUF A ≤ C.qEpsColl rt q qs +
    (ω + ζ * C.qOmega rt q qs mode η g (C.famPick A (q .H3)) C.finBit 0) ^ 2

/-- Deterministic signing with a public constant `ρ` (the specification takes zero). The factor
`rt (q H₃)` makes the bound useful only up to `2^(λ/3 - 9)` to `2^(λ/3 - 14)` queries. -/
def QEufCmaDet : Prop := QForAll fun C A q qs mode η g rt => ∀ ρ,
  C.advQEUFDet ρ A ≤ C.qEpsColl rt q qs + (C.qOmegaEuf rt q qs mode η g (C.famPunct A)
    + rt (q .H3) * C.qOmega rt q qs mode η g (C.famFind A) C.finBit 0) ^ 2

/-- A variant that is not in the specification: deterministic signing with a secret `ρ`. The paper's
bound has the term for `H₃` outside the square. -/
def QEufCmaSecret : Prop := QForAll fun C A q qs mode η g rt =>
  C.advQEUFSecret A ≤ C.qEpsColl rt q qs + (C.qOmegaEuf rt q qs mode η g (C.famFixed A)
    + 2 * q .H3 * rt (1 / 2 ^ C.P.lam)) ^ 2

/-- `B` makes at most `h t` queries to oracle `t`, of which at most `q t` in superposition. -/
def QCounts {S : Sig} {m d : Nat} {α : Type} (isRO : Tag → S.Q → Bool) (h q : Tag → Nat)
    (B : QProg S m d α) : Prop :=
  ∀ t, B.AtMost (isRO t) (·.tag = t) (h t) ∧ B.AtMost (fun _ => false) (·.tag = t) (q t)

def isPrpRO (t : Tag) : Ctx.QPrpQ → Bool
  | .ro q => q.tag = t
  | .prp _ => false

def FamResources (C : Ctx) {d : Nat} {α : Type} (F : C.QFam d α) (fin : C.Final α) (q : Tag → Nat)
    (qs : Nat) : Prop :=
  let h (t : Tag) := q t + (2 * C.P.nmult + C.P.tau + 2) * (qs + 3)
  let B := C.qTreeAdv F fin
  B.AtMost C.isTree (fun _ => false) qs ∧ B.AtMost C.isWideTree (fun _ => false) 0 ∧
  QCounts Ctx.isTreeRO h q B ∧
  (∀ pk, QCounts (fun t (x : Query) => x.tag = t) h q (C.qPrgAdv F fin pk)) ∧
  ∀ l, C.QMuBounded (C.qMuAdv B l) qs C.muBlocks ∧
    QCounts Ctx.isMuRO (fun t => h t + qs) q (C.qMuAdv B l) ∧
    ∀ J, (C.qPrpAdv (C.qMuAdv B l) J).AtMost Ctx.QPrpQ.isPrp (fun _ => false) C.muBlocks ∧
      QCounts isPrpRO (fun t => h t + 2 * qs) q (C.qPrpAdv (C.qMuAdv B l) J)

/-- Oracle calls of the reductions. -/
def QResources : Prop := QForAll fun C A q qs _ _ _ _ =>
  (∀ F ∈ [C.famRand A, C.famFixed A, C.famPunct A], FamResources C F C.finEuf q qs ∧
    QCounts (fun t (x : Query) => x.tag = t) (fun t => q t + (2 * C.P.nmult + C.P.tau + 2) * (qs + 3)) q
      (C.qInjAdv F C.finEuf)) ∧
  ∀ F ∈ [C.famPick A (q .H3), C.famFind A], FamResources C F C.finBit q qs

/-! ## The statements are not vacuous -/

/-- Weights are probabilities. -/
def QProbRange : Prop := ∀ (m d : Nat) (p : QProg (RO m) m d Bool), 0 ≤ probQROM p ∧ probQROM p ≤ 1

/-- All gates preserve the norm. -/
def QProg.Unitary {S : Sig} {m d : Nat} {α : Type} : QProg S m d α → Prop
  | .pure _ => True
  | .unif _ k => ∀ i, Unitary (k i)
  | .query _ k => ∀ r, Unitary (k r)
  | .gate U _ k => (∀ ψ, qnorm (applyGate U ψ) = qnorm ψ) ∧ Unitary k
  | .measure _ k => ∀ r, Unitary (k r)
  | .qquery _ _ _ k => Unitary k

/-- No weight is lost without shrinking gates. -/
def QTotal : Prop := ∀ (m d : Nat) (p : QProg (RO m) m (d + 1) Bool), p.Unitary →
  probQROM p + probQROM (p.bind fun b => .pure (!b)) = 1

/-- On classical forgers the quantum game is the classical game. -/
def QExtends : Prop :=
  ∀ (C : Ctx) (A : C.WForger) (q : Tag → Nat) (qs : Nat),
    let B : C.QForger := ⟨1, fun pk => .ofProg (A pk)⟩
    C.advQEUF B = C.advEUFWire false A ∧ C.advQEUFDet 0 B = C.advEUFWire true A ∧
      (C.WBounded A q qs → C.QBounded B q qs)

/-- The model is quantum: one superposition query decides whether the low bits of two oracle values
agree (Deutsch), which a classical program with one query cannot do. `check b` asks both points. -/
def QDeutsch : Prop :=
  let x0 : Query := ⟨.H0, [false]⟩
  let x1 : Query := ⟨.H0, [true]⟩
  let check (b : Bool) : Prog (RO 8) Bool :=
    .query x0 fun a0 => .query x1 fun a1 => .pure (b == (a0.getLsbD 0 == a1.getLsbD 0))
  (∃ p : QProg (RO 8) 8 4 Bool, p.AtMost (fun _ => true) (fun _ => true) 1 ∧
    probQROM (p.bind fun b => .ofProg (check b)) = 1) ∧
  ∀ p : Prog (RO 8) Bool, p.AtMost (fun _ => true) 1 → probROM (p.bind check) ≤ 1 / 2

/-- The hypotheses can be met: a root function exists, `g = 1` and `qrep = qs` are always allowed. -/
def QHypotheses : Prop := (∃ rt, Ctx.IsRoot rt) ∧ ∀ (C : Ctx),
  C.Unguessable 1 ∧ ∀ A q qs, C.QBounded A q qs → C.QRepeats A qs

/-- The terms for the key cannot be dropped. A forger that searches for the key wins without signatures and has advantage
zero against the tree. The reduction to A1 then has advantage above `2^-14` or, for FAEST-EM only, the reduction to A3 has. -/
def QKeySearch : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    C.TablesOK → ∃ A : C.QForger, C.QBounded A (fun _ => 2 ^ 32) 0 ∧ 9 / 10 < C.advQEUF A ∧
      let F := C.famRand A
      C.advQTree (1 / 2 ^ 10) (C.qTreeAdv F C.finEuf) = 0 ∧
      (1 / 2 ^ 14 < C.advQPrg (1 / 2 ^ 10) (C.qPrgAdv F C.finEuf) ∨
        C.P.em = true ∧ 1 / 2 ^ 14 < C.advQInj (C.qInjAdv F C.finEuf))

/-! ## Concrete consequences -/

/-- The advantages of the reductions for `F` and `fin`: at most `a₂` against the tree assumption and at
most `a` against A1. -/
def Ctx.AdvLe (C : Ctx) {d : Nat} {α : Type} (qs : Nat) (mode : Ctx.TreeMode) (η a₂ a : Rat) (F : C.QFam d α)
    (fin : C.Final α) : Prop :=
  let B := C.qTreeAdv F fin
  (match mode with
    | .tree => C.advQTree η B ≤ a₂
    | .mu => ∀ h < C.nh, C.advQMU η (C.qMuAdv B h) ≤ a₂
    | .prp => ∀ h < C.nh, ∀ J < C.P.tau * qs, C.advQPRP η (C.qPrpAdv (C.qMuAdv B h) J) ≤ a₂) ∧
  C.advQPrg η (C.qPrgAdv F fin) ≤ a

/-- `rand` and `det` are the unrestricted games; `once` is randomised signing of distinct messages, or
the variant with a secret `ρ`. -/
inductive QGame where
  | rand | det | once

/-- The forger's queries in the rows, classical or in superposition: `q` to each oracle, and for each signature one more to
`H₂⁰` and to `H₄`, which give its IV. -/
def qBudget (q qs : Nat) : Tag → Nat
  | .H20 | .H4 => q + qs
  | _ => q

/-- With the queries `qBudget q qs` for `q = 2^lq`, `qs = 2^lqs` signatures and advantages at most
`(2^lf q² + 2^22 qs) / 2^λ` (`16` in the place of `2^lf` for PRP security), the forger wins with probability
at most `2^-lt`. Triples are for `λ = 128, 192, 256`. `g` is `2^lg / 2^λ`, or `1` if `noA5`; `η` is `2^-10`,
or `2^-(lqs + 14)` for PRP security. These advantages are plausible only if the forger's own AES work
satisfies `Tc + Tq² ≲ q² + 2^21 qs`. -/
structure QRow where
  game : QGame
  prp : Bool := false
  noA5 : Bool := false
  lqs : Nat := 64
  lf : Nat := 14
  lg : Nat := 22
  lq : Option Nat × Nat × Nat
  lt : Nat × Nat × Nat := (1, 1, 1)

/-- For AES the values of the advantages are heuristic. `lf = 14` counts the cipher calls of the key tests with
ideal-cipher values; `lf = 32` is an unmeasured estimate that also charges the reversible prover. -/
def qRows : List QRow := [
  { game := .rand, lq := (some 40, 72, 104) }, { game := .det, lq := (some 29, 54, 76) },
  { game := .once, lq := (some 50, 81, 113) },
  { game := .rand, lf := 32, lq := (some 36, 68, 100) }, { game := .det, lf := 32, lq := (some 27, 48, 70) },
  { game := .once, lf := 32, lq := (some 41, 72, 104) },
  -- a smaller target
  { game := .rand, lq := (some 35, 67, 99), lt := (20, 20, 20) },
  { game := .det, lg := 21, lq := (some 10, 48, 69), lt := (20, 20, 20) },
  -- without A5
  { game := .rand, noA5 := true, lqs := 32, lq := (some 48, 60, 60) },
  { game := .det, noA5 := true, lqs := 32, lq := (some 27, 27, 27) },
  { game := .once, noA5 := true, lqs := 32, lq := (some 50, 60, 60) },
  -- single-key PRP security for the tree, plus A1 and A5
  { game := .rand, prp := true, lf := 32, lq := (none, 57, 88) },
  { game := .det, prp := true, lf := 32, lq := (none, 32, 59) },
  { game := .rand, prp := true, lqs := 32, lq := (some 41, 73, 104) },
  { game := .det, prp := true, lqs := 32, lq := (some 27, 48, 70) },
  -- near the floor
  { game := .rand, lg := 14, lq := (some 27, 38, 38), lt := (26, 87, 150) },
  { game := .det, lq := (some 16, 16, 16), lt := (14, 77, 141) }]

def QRow.logQ (r : QRow) (l : Nat) : Option Nat :=
  if l = 128 then r.lq.1 else some (if l = 192 then r.lq.2.1 else r.lq.2.2)
def QRow.target (r : QRow) (l : Nat) : Rat :=
  1 / 2 ^ (if l = 128 then r.lt.1 else if l = 192 then r.lt.2.1 else r.lt.2.2)
def QRow.eta (r : QRow) : Rat := 1 / 2 ^ (if r.prp then r.lqs + 14 else 10)
def QRow.g (r : QRow) (l : Nat) : Rat := if r.noA5 then 1 else 2 ^ r.lg / 2 ^ l
def QRow.adv (r : QRow) (lf l q : Nat) : Rat := (2 ^ lf * q * q + 2 ^ 22 * 2 ^ r.lqs : Nat) / 2 ^ l

/-- The rows, for the final test `fin`, the further hypothesis `extra C F qs` and the three games. -/
def QRowsHold (fin : (C : Ctx) → C.Final (Bits × Bits))
    (extra : (C : Ctx) → {d : Nat} → C.QFam d (Bits × Bits) → Nat → Prop)
    (adv : (C : Ctx) → C.QForger → Rat) (advDet : (C : Ctx) → C.Key → C.QForger → Rat)
    (advSecret : (C : Ctx) → C.QForger → Rat) : Prop :=
  ∀ r ∈ qRows, ∀ (s : ParamSet) (T : Tables s.params) (b : Bool),
    let C := faest s T b
    let l := C.P.lam
    C.TablesOK → ∀ mode, (mode = .prp ↔ r.prp = true) → ∀ e, r.logQ l = some e →
    ∀ A : C.QForger, C.QBounded A (qBudget (2 ^ e) (2 ^ r.lqs)) (2 ^ r.lqs) → C.Unguessable (r.g l) →
    let a := r.adv r.lf l (2 ^ e)
    let a₂ := r.adv (if r.prp then 4 else r.lf) l (2 ^ e)
    let Win (F : C.QFam A.d (Bits × Bits)) := C.AdvLe (2 ^ r.lqs) mode r.eta a₂ a F (fin C) ∧
      (C.P.em = true → C.advQInj (C.qInjAdv F (fin C)) ≤ a) ∧ extra C F (2 ^ r.lqs)
    let Find (F : C.QFam A.d Bool) := C.AdvLe (2 ^ r.lqs) mode r.eta a₂ a F C.finBit
    match r.game with
    | .rand => Win (C.famRand A) → Find (C.famPick A (2 ^ e)) → adv C A ≤ r.target l
    | .det => Win (C.famPunct A) → Find (C.famFind A) → ∀ ρ, advDet C ρ A ≤ r.target l
    | .once => (C.QRepeats A 1 → Win (C.famRand A) → adv C A ≤ r.target l) ∧
        (Win (C.famFixed A) → advSecret C A ≤ r.target l)

def QConcrete : Prop :=
  QRowsHold Ctx.finEuf (fun _ _ _ _ => True) Ctx.advQEUF Ctx.advQEUFDet Ctx.advQEUFSecret

end Faest
