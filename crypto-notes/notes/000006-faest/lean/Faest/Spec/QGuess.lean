import Faest.Spec.QSUF
/-!
# The theorems with A5 as a game

They are proved in `Faest/QMainGuess.lean` and `Faest/QProof/GuessConcrete.lean`; the scope is that of
`QStatement.lean` and `QSUF.lean`, whose theorems assume `Unguessable g`, a worst case over all IVs. Here the
hypothesis is that one explicit program wins a game with probability at most `g`: name `iv_pre`, `μ` and `c`,
and win if a root drawn afterwards has first correction vector `c` under the IV `H₄(iv_pre ‖ μ)`. This is the
paper's A5 with the IV taken through `H₄`; the program differs from the paper's and needs no compressed
oracle. `Unguessable g` implies the hypothesis (`QGuessLe`).

What is gained: a weak IV of AES, even known as advice, is discounted by about `q₄² / 2^128`, the cost of
a search on `H₄`; nothing is gained from `2^64` queries in superposition on (`qBudget` admits them at `2^64` signatures),
except for uniform forgers. What is not: the intended value is at most
`2^20 / 2^λ` (`IdealUnguessable`; the rows assume `2^14 / 2^λ` to `2^22 / 2^λ`) whatever the running time, too small to observe. A5 is therefore
exempt from the reading `(Tc + Tq²) / 2^λ`, under which the bounds would be void for `λ = 128` and much
weaker for `λ = 192` at `2^64` signatures. The first two rows need `log₂ g` at most `-88, -95, -127` and `-103, -124, -161`
(`python/bounds/lean_rows.py` of the paper). The paper's derivation of
A5 from PRP security gives larger values and is not formalised. Removing the oracle from this game needs
an exact simulation, not a PRF.
-/
namespace Faest
open Prog hiding pure bind

/-- Measure bits `n - 1, …, 0` of a value held by the basis states. -/
def QProg.measureBits {S : Sig} {m d : Nat} (f : Fin d → Nat → Bool) : Nat → Bits → QProg S m d Bits
  | 0, acc => .pure acc
  | n + 1, acc => .measure (f · n) fun b => measureBits f n (b :: acc)

/-- Stop before query number `i` to oracle `t` and output its input; for a superposition query, measure
the first `n` bits. The output is empty if the program ends first. As for `pick`, the oracles that a
superposition query touches are taken as known from the program text. -/
def QProg.stopAt {m d : Nat} {α : Type} (t : Tag) (n : Nat) :
    QProg (RO m) m d α → Nat → QProg (RO m) m d Bits
  | .pure _, _ => .pure []
  | .unif j k, i => .unif j fun a => stopAt t n (k a) i
  | .query q k, i =>
    if q.tag = t then (if i = 0 then .pure q.inp else .query q fun r => stopAt t n (k r) (i - 1))
    else .query q fun r => stopAt t n (k r) i
  | .gate U h k, i => .gate U h (stopAt t n k i)
  | .measure b k, i => .measure b fun r => stopAt t n (k r) i
  | .qquery x put h k, i =>
    if (List.finRange d).any fun w => (x w).tag = t then
      (if i = 0 then measureBits (fun w j => (x w).inp.getD j false) n []
       else .qquery x put h (stopAt t n k (i - 1)))
    else .qquery x put h (stopAt t n k i)

namespace Ctx
variable (C : Ctx) {d : Nat} {α : Type}

/-- A5, as a game. -/
def advQGuess (B : QProg C.O C.P.M d (BitVec 128 × C.Mu × BitVec C.P.ell)) : Rat :=
  probQROM (B.bind fun g => .ofProg ((C.hash .H4 (C.zH4 g.1 g.2.1) 128).bind fun iv =>
    (bits C.P.lam).bind fun r => .pure (C.firstCorr r iv == g.2.2)))

/-- The real signer, with fresh random answers in the place of `H₃`. -/
def freshOracles (k : C.Key) (pk : PK C.P) : (q : WQ) → Prog C.O (C.WSig.R q)
  | .ro q => ask (S := C.O) q
  | .sign msg =>
    ((C.sign k pk msg 0).bind fun σ => .pure (σ.map Signature.toBits)).lift (S := C.O) fun q =>
      if q.tag = .H3 then bits C.P.M else ask (S := C.O) q

/-- The `iv_pre`, `μ` and `c₁` in an input of `H₂¹`. Other strings give some legal guess. -/
def guessOf (z : Bits) : BitVec 128 × C.Mu × BitVec C.P.ell :=
  (ofBits _ (z.drop (z.length - 128)), ofBits _ z, ofBits _ (z.drop (4 * C.P.lam)))

/-- Run the adversary with a key of one's own, stop at one of the first `n` queries to `H₂¹` (of the
adversary or of the signer), and output what its input names. -/
def qGuessAdv (F : C.QFam d α) (n : Nat) : QProg C.O C.P.M d (BitVec 128 × C.Mu × BitVec C.P.ell) :=
  (QProg.ofProg C.keyGen).bind fun (k, pk) => .unif (n - 1) fun i =>
    (((F (· == k) pk).lift (C.freshOracles k pk)).stopAt .H21
      (4 * C.P.lam + (C.P.tau - 1) * C.P.ell + 10 * C.P.nmult + 128) i).bind fun z => .pure (C.guessOf z)

/-- The advantage that `g` must bound. Only `q H₂¹ + qs` queries exist; the other positions are filler. -/
def guessAdvOf (F : C.QFam d α) (q : Tag → Nat) (qs : Nat) : Rat :=
  C.advQGuess (C.qGuessAdv F (q .H21 + 2 * qs))

end Ctx

/-- `QForAll` without `Unguessable`. -/
def QForAllG (P : (C : Ctx) → C.QForger → (Tag → Nat) → Nat → Ctx.TreeMode → Rat → (Rat → Rat) → Prop) :
    Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    C.TablesOK → ∀ (A : C.QForger) (q : Tag → Nat) (qs : Nat), C.QBounded A q qs →
    ∀ mode, (mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128) →
    ∀ η : Rat, 0 ≤ η → η ≤ 1 / 8 → ∀ rt, Ctx.IsRoot rt → P C A q qs mode η rt

/-- `QEufCma` and `QSufCma`. -/
def QCmaG : Prop := QForAllG fun C A q qs mode η rt => ∀ qrep : Nat, C.QRepeats A qrep → ∀ g,
  let ζ := 2 * q .H3 * rt (qrep / 2 ^ C.P.lam)
  let F := C.famRand A
  let F' := C.famPick A (q .H3)
  let ω := C.qOmegaEuf rt q qs mode η g F
  let ωs := C.qOmegaSuf rt q qs mode η g F
  let ω' := C.qOmega rt q qs mode η g F' C.finBit 0
  C.guessAdvOf F q qs ≤ g →
  (C.advQEUF A ≤ C.qEpsColl rt q qs + (ω + ζ) ^ 2 ∧ C.advQSUF A ≤ C.qEpsColl rt q qs + (ωs + ζ) ^ 2) ∧
  (C.guessAdvOf F' q qs ≤ g → C.advQEUF A ≤ C.qEpsColl rt q qs + (ω + ζ * ω') ^ 2 ∧
    C.advQSUF A ≤ C.qEpsColl rt q qs + (ωs + ζ * ω') ^ 2)

/-- `QEufCmaDet` and `QSufCmaDet`. -/
def QCmaDetG : Prop := QForAllG fun C A q qs mode η rt => ∀ ρ g,
  let F := C.famPunct A
  let F' := C.famFind A
  let ω' := C.qOmega rt q qs mode η g F' C.finBit 0
  C.guessAdvOf F q qs ≤ g → C.guessAdvOf F' q qs ≤ g →
  C.advQEUFDet ρ A ≤ C.qEpsColl rt q qs
    + (C.qOmegaEuf rt q qs mode η g F + rt (q .H3) * ω') ^ 2 ∧
  C.advQSUFDet ρ A ≤ C.qEpsColl rt q qs
    + (C.qOmegaSuf rt q qs mode η g F + rt (q .H3) * ω') ^ 2

/-- `QEufCmaSecret` and `QSufCmaSecret` (a variant that is not in the specification). -/
def QCmaSecretG : Prop := QForAllG fun C A q qs mode η rt => ∀ g,
  let F := C.famFixed A
  let ζ := 2 * q .H3 * rt (1 / 2 ^ C.P.lam)
  C.guessAdvOf F q qs ≤ g →
  C.advQEUFSecret A ≤ C.qEpsColl rt q qs + (C.qOmegaEuf rt q qs mode η g F + ζ) ^ 2 ∧
  C.advQSUFSecret A ≤ C.qEpsColl rt q qs + (C.qOmegaSuf rt q qs mode η g F + ζ) ^ 2

/-- The hypothesis on the game is implied by the statistical one. -/
def QGuessLe : Prop := ∀ (C : Ctx) (g : Rat), C.Unguessable g →
  ∀ (d : Nat) (B : QProg C.O C.P.M d (BitVec 128 × C.Mu × BitVec C.P.ell)), C.advQGuess B ≤ g

/-- Oracle calls of the reduction. It runs the real grinding loop: at most `2^32` and on average `1/p_adm`
classical queries to `H₂³` for each signature. -/
def QGuessResources : Prop := QForAllG fun C A q qs _ _ _ => ∀ n,
  let h (t : Tag) := q t + (if t = .H23 then 2 ^ 32 else 2 * C.P.nmult + C.P.tau + 2) * qs
  (∀ F ∈ [C.famRand A, C.famFixed A, C.famPunct A],
    QCounts (fun t (x : Query) => x.tag = t) h q (C.qGuessAdv F n)) ∧
  ∀ F ∈ [C.famPick A (q .H3), C.famFind A], QCounts (fun t (x : Query) => x.tag = t) h q (C.qGuessAdv F n)

/-- `QRowsHold` with the advantages in the game in the place of `Unguessable`. -/
def QRowsHoldG (fin : (C : Ctx) → C.Final (Bits × Bits))
    (extra : (C : Ctx) → {d : Nat} → C.QFam d (Bits × Bits) → Nat → Prop)
    (adv : (C : Ctx) → C.QForger → Rat) (advDet : (C : Ctx) → C.Key → C.QForger → Rat)
    (advSecret : (C : Ctx) → C.QForger → Rat) : Prop :=
  ∀ r ∈ qRows, ∀ (s : ParamSet) (T : Tables s.params) (b : Bool),
    let C := faest s T b
    let l := C.P.lam
    C.TablesOK → ∀ mode, (mode = .prp ↔ r.prp = true) → ∀ e, r.logQ l = some e →
    ∀ A : C.QForger, C.QBounded A (qBudget (2 ^ e) (2 ^ r.lqs)) (2 ^ r.lqs) →
    let a := r.adv r.lf l (2 ^ e)
    let a₂ := r.adv (if r.prp then 4 else r.lf) l (2 ^ e)
    let Win (F : C.QFam A.d (Bits × Bits)) := C.AdvLe (2 ^ r.lqs) mode r.eta a₂ a F (fin C) ∧
      (C.P.em = true → C.advQInj (C.qInjAdv F (fin C)) ≤ a) ∧ extra C F (2 ^ r.lqs) ∧
      C.guessAdvOf F (qBudget (2 ^ e) (2 ^ r.lqs)) (2 ^ r.lqs) ≤ r.g l
    let Find (F : C.QFam A.d Bool) := C.AdvLe (2 ^ r.lqs) mode r.eta a₂ a F C.finBit ∧
      C.guessAdvOf F (qBudget (2 ^ e) (2 ^ r.lqs)) (2 ^ r.lqs) ≤ r.g l
    match r.game with
    | .rand => Win (C.famRand A) → Find (C.famPick A (2 ^ e)) → adv C A ≤ r.target l
    | .det => Win (C.famPunct A) → Find (C.famFind A) → ∀ ρ, advDet C ρ A ≤ r.target l
    | .once => (C.QRepeats A 1 → Win (C.famRand A) → adv C A ≤ r.target l) ∧
        (Win (C.famFixed A) → advSecret C A ≤ r.target l)

def QConcreteG : Prop :=
  QRowsHoldG Ctx.finEuf (fun _ _ _ _ => True) Ctx.advQEUF Ctx.advQEUFDet Ctx.advQEUFSecret

def QSufConcreteG : Prop :=
  QRowsHoldG Ctx.finSuf
    (fun C _ F qs => C.advQSPR (C.qSprAdv F) ≤ (1 + 2 * C.P.lam * C.P.L * C.D * qs : Nat) / 2 ^ C.P.lam)
    Ctx.advQSUF Ctx.advQSUFDet Ctx.advQSUFSecret

/-- The hypotheses of all rows of `QConcreteG` and `QSufConcreteG` hold together. Every forger has a copy within the same
bounds that keeps a fraction `ε = 2^-λ` of its advantage. All reductions for the copy have advantage at most `ε`, and no
row assumes less. -/
def QRowsWitness : Prop := ∀ (C : Ctx) (A : C.QForger), ∃ B : C.QForger,
  let ε : Rat := 1 / 2 ^ C.P.lam
  (∀ q qs, C.QBounded A q qs → C.QBounded B q qs) ∧ (∀ n, C.QRepeats A n → C.QRepeats B n) ∧
  C.advQEUF B = ε * C.advQEUF A ∧ (∀ ρ, C.advQEUFDet ρ B = ε * C.advQEUFDet ρ A) ∧
  (∀ q qs mode η, 0 ≤ η →
    (∀ F ∈ [C.famRand B, C.famFixed B, C.famPunct B], ∀ fin, C.AdvLe qs mode η ε ε F fin ∧
      C.advQInj (C.qInjAdv F fin) ≤ ε ∧ C.advQSPR (C.qSprAdv F) ≤ ε ∧ C.guessAdvOf F q qs ≤ ε) ∧
    ∀ n, ∀ F ∈ [C.famPick B n, C.famFind B], C.AdvLe qs mode η ε ε F C.finBit ∧ C.guessAdvOf F q qs ≤ ε) ∧
  ∀ r ∈ qRows, 0 ≤ r.eta ∧ ε ≤ r.g C.P.lam ∧ ∀ lf q, ε ≤ r.adv lf C.P.lam q

end Faest
