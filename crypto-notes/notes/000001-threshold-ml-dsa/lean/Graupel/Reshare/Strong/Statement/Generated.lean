import Graupel.Reshare.Strong.Statement.Solvers
import Graupel.Statement.IdealKeygen.Resharing.Costs
import Graupel.Statement.IdealKeygen.Strong.Claim
/-! # Graupel across resharing after the ideal key generation: the strong form by points

The claims follow form (i) of Theorem 2 in proofs/graupel-strong.md, on Theorem 3(a) of proofs/graupel-keygen.md, after the
ideal key generation. The run is that of IdealKeygen.Resharing.Game, and the goal is that of Goal. The bounds and their
figures are those of Dealt, over the two problems on the table at width 3.2 and under the premise of IdealKeygen.Game, which
an evaluator that passes no block meets. The choice and the change count as messages. An attempt is released by the reading
under the opening key. Form (i) counts answered attempts, which Answered and IdealAnswered cover, and InClear prices the
reading in the clear.

There are two forms, as in IdealKeygen.Resharing.Claim and with its limits. With real links the term outer pays for them and
honest decapsulation keys stay hidden, so this is not the game that the proof of Theorem 3(a) joins. Ideal has random functions under the keys
of honest ends and no term outer. It is near that game and differs in the three points that are listed
there. Linked bounds the real game by the run with ideal links on the packed list, and says nothing once the keys are shown.

A list wins only if the changed table has short errors, which no party tests. With real links it wins only if no honest new
party stored a share under the picked handle, an abort that no party tests and no claim here prices. Six kinds of terms have
content only if the adversary's sampler is code: those on MSIS, the hash, ML-KEM, the PRF, the opening key and circular
security. With ideal links the first and the last two remain.

Not covered: the step from the protocol of key generation to either game, so the claims here do not give Theorem 2 as a whole;
the reading under the key that the honest shares define (form (ii) of Theorem 2); seeds from one coin; the count in the clear
with ideal links; and what Dealt does not cover. The controls are in Witness/Spec. -/
noncomputable section
namespace Graupel.Reshare.Strong.Generated
open Classical Finset Function Common Common.Threshold
open Common (Nothing)
open Graupel.Proof.Two
open Graupel.Tamper (Short)
open Graupel.Tamper.Release (Test Opens Clear)
open Graupel.IdealKeygen (Correct)
open Graupel.IdealKeygen.Strong (drawing Drift.real)
open Graupel.Reshare.AfterKeygen (Phase Rings isOracle view playing picking seated title)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))

/-! ## The game -/
/-- The replies to moves, to the change and to the choice. -/
abbrev Reply := AfterKeygen.Reply F
/-- The run of IdealKeygen.Resharing.Game. The state holds the key stores and the shares of the set-up, and the phase. The run
passes if the change was made, the errors are short and no new share was stored under the picked handle. -/
def course (test : Test E) : Course F (Reply F) where
  σ := (Rings L kem × (Party → RQ)) × Phase F
  start k κ x := (view F (issued C k) κ.table x, (k, x), .dealt κ)
  answer y s := (fun r => (r.1, s.1, r.2)) <$> AfterKeygen.answer F C test s.1.1 s.1.2 y s.2
  ended
    | (_, .running κ h g l formed) => if Short κ ∧ ∀ y ∈ h, y ∉ formed then some ⟨F, g.log, l⟩ else none
    | _ => none
/-- The chance that the run passes and A lists a valid signature at a point that no released attempt picked, or two different
valid signatures at one point. -/
def forge (test : Test E) (A : Lister F (Reply F)) : ℝ := (course F C test).success pointGoal A

/-! ## The solvers -/
/-- A call of the hash of FIPS 204. -/
def hash (y : Bytes) : Prog (AfterKeygen.Call F) (Reply F) Out := call (R := Reply F) (Sum.inl (Sum.inl (.oracle (.inl (.H y)))))
/-- The first layers. -/
def front (n : ℕ) := (sifting F n (hash F)).comp (packing F n (hash F))
/-- The caller of the stores, as in IdealKeygen.Resharing.Layers, with the verdict of this folder. -/
def toStores (test : Test E) :=
  (playing F C (fun g => verdict (F.naming g) (Apart (F.naming g))) false test).comp (picking F C Bool)
set_option exponentiation.threshold 600 in
/-- The layers from the first ones down to the ideal signer are those of IdealKeygen.Resharing.Layers, and the solvers that play
the ideal signer are those of IdealKeygen.Strong.Claim. The solver of MSIS plays the run G. -/
def solvers (G : Course F (Reply F)) (n : ℕ) : Solvers F (Reply F) where
  msis := (sifting F n (hash F)).comp (G.toMsis n)
  collision := (front F n).comp (AfterKeygen.toCollision F C)
  stores := (front F n).comp (toStores F C Opens)
  opening := ((front F n).comp (AfterKeygen.Solver.central F C)).comp IdealKeygen.Strong.toOpening
  circular := ((front F n).comp (AfterKeygen.Solver.central F C)).comp IdealKeygen.Strong.toCircular
  generator := ((front F n).comp (AfterKeygen.Solver.tableless F C)).comp (Tamper.Strong.toBlocks drawing)
  lock m := (((front F n).comp (AfterKeygen.Solver.freshBlocks F C)).comp (Tamper.Strong.toLock drawing)).comp
    (Lock.reduction (Proof.Sign.setup caps engine) m)
  forger := ((front F n).comp (AfterKeygen.Solver.freshBlocks F C)).comp (Tamper.Strong.toForger Drift.real)
  openingGame := IdealKeygen.openingLwe
  circularGame := IdealKeygen.circular
/-- The solvers for the real game. -/
abbrev onReal (n : ℕ) := solvers F C (course F C Opens) n

/-! ## The claims with real links -/
section
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
/-- Against a classical adversary, where x prices the solver of the generator and y the key-only forger. -/
def UnforgeableWith : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
  (A : Lister F (Reply F)) (qH M n : ℕ), Fits C → 0 ≤ ε → Correct E ε → Bounded (isOracle F) A qH M n →
  let S := onReal F C n
  forge F C Opens A ≤ S.terms A x y (S.outer C A) (bound (calls (qH + 11 * n) M) ε)
/-- The same in the quantum random oracle model. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableWith : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
  (B : QuantumLister F (Reply F)) (q d h M n : ℕ), Fits C → 0 ≤ ε → Correct E ε → QuantumBounded (isOracle F) B q d h M n →
  let S := onReal F C n
  forge F C Opens B.shadow ≤ S.terms B.shadow x y (S.outer C B.shadow) (quantumBound (d * q + calls (q + (h + 11 * n)) M) ε)
end
/-- The two bounds, with the generator's own problem and key-only forgery against the stock verifier of ML-DSA-65. -/
def Unforgeable : Prop := UnforgeableWith (advantage generator) (World.rom.nma65 true)
def QuantumUnforgeable : Prop := QuantumUnforgeableWith (advantage generator) (World.rom.nma65 true)
/-- Each choice of the two terms, classical and quantum, and the stock signer for classical adversaries. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y ∧ QuantumUnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
/-- For each goal, the counts on ciphertexts and in the clear differ by ε at most, so the bounds hold in the clear at ε more. -/
def InClear : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (α : Type) (win : Win E L kem α) A ε,
  0 ≤ ε → Correct E ε → |(course F C Clear).success win A - (course F C Opens).success win A| ≤ ε
/-- The count by answered attempts, which form (i) of Theorem 2 in proofs/graupel-strong.md uses, lies below the count by each test. -/
def Answered : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Lister F (Reply F)) test,
  forge F C Tamper.Release.Answered A ≤ forge F C test A
/-- The counts of the solvers, and the step to one capsule. -/
def Costs : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C n, (onReal F C n).Costs (isOracle F) C n
def Lifted : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C n, (onReal F C n).Lifted (isOracle F) C n
def FromCca : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C n, (onReal F C n).FromCca C

/-! ## Ideal links -/
/-- The values of random functions that were drawn so far: under stored pair keys, and under the other hidden keys. -/
abbrev Memo (L : Line) (CT : Type) := (c : PrfAsk L CT ⊕ PrfAsk L CT) → Option (Two PrfAsk.Ans PrfAsk.Ans c)
/-- A call of an oracle goes through, and each value of a random function is drawn at its first use and kept. -/
def functions : (y : PrfAsk L kem.CT ⊕ (Oracles ⊕ Empty) ⊕ PrfAsk L kem.CT) → Memo L kem.CT → Prog Oracles Oracles.Ans
    (Two PrfAsk.Ans (Two (Two Oracles.Ans Nothing) PrfAsk.Ans) y × Memo L kem.CT)
  | .inl c, U => keeps (V := Oracles.Ans) (laws (·.2.dist) (·.2.dist)) (.inr (.inl c)) U
  | .inr (.inl (.inl z)), U => (·, U) <$> call z
  | .inr (.inl (.inr e)), _ => e.elim
  | .inr (.inr c), U => keeps (V := Oracles.Ans) (laws (·.2.dist) (·.2.dist)) (.inr (.inr c)) U
/-- The run of the game ideal in IdealKeygen.Resharing.Claim: the caller of the stores over the stores at level 6, with random
functions under all keys with no corrupt end. The state is ((((choice, test, name, keys, players, record), picked keys), key
pairs, stores), drawn values). Here choice is some () until the choice is made, test is none until the change and then says
whether the errors are short, and name is the input whose hash names the first sharing. The run passes if the errors are
short, the inputs of honest parties have different hashes and the stores pass the test sound. -/
def linked (test : Test E) : Course F (Reply F) where
  σ := ((toStores F C test).comp (toPrf F C 6)).σ × Memo L kem.CT
  start k κ x := (view F (issued C k) κ.table x, (((some (), none, seated F C (issued C k) κ x (title none κ.table)), fun _ => none),
    k, .start C 6 k.2), fun _ => none)
  answer y s := (fun r => (r.1.1, r.1.2, r.2)) <$> (((toStores F C test).comp (toPrf F C 6)).host y s.1).serve functions s.2
  ended s := let ⟨g, _, p, l⟩ := s.1.1.1.2.2
    if s.1.1.1.2.1 = some true ∧ Apart (F.naming g) p.trace ∧ sound true s.1.2.2 then some ⟨F.naming g, p.log, l⟩ else none
/-- Both bounds for this run, with no term on the hash, ML-KEM or the PRF, for each choice of the two terms of FromStandard. -/
def IdealAt (kem : Kem) : Prop := ∀ (E : Evaluator) (L : Line) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ) (M n : ℕ),
  Fits C → 0 ≤ ε → Correct E ε → ∀ x ∈ generatorTerms, let G := linked F C Opens; let S := solvers F C G n
  (∀ y, (y ∈ keyTerms ∨ ∃ passes pre k, 814 ≤ passes ∧ passes ≤ 2 ^ 64 ∧ y = advStock passes pre k) →
    ∀ (A : Lister F (Reply F)) qH, Bounded (isOracle F) A qH M n →
      G.success pointGoal A ≤ S.terms A x y 0 (bound (calls (qH + 11 * n) M) ε)) ∧
  ∀ y ∈ keyTerms, ∀ (B : QuantumLister F (Reply F)) q d h, QuantumBounded (isOracle F) B q d h M n →
    G.success pointGoal B.shadow ≤ S.terms B.shadow x y 0 (quantumBound (d * q + calls (q + (h + 11 * n)) M) ε)
def Ideal : Prop := ∀ kem, IdealAt kem
/-- The bounds hold when the adversary is shown the decapsulation keys of all machines. -/
def Shown : Prop := ∀ kem : Kem, IdealAt kem.shown
/-- In this run too, the count by answered attempts lies below the count by each test. -/
def IdealAnswered : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Lister F (Reply F)) test,
  (linked F C Tamper.Release.Answered).success pointGoal A ≤ (linked F C test).success pointGoal A
/-- The real game lies below the term on MSIS, the term outer and this run, where the packed list meets the goal beyond. -/
def Linked : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C n (A : Lister F (Reply F)), Fits C →
  (∀ x, Leaves (·.2.2.length ≤ n) (A x)) → let S := onReal F C n
  forge F C Opens A ≤ World.rom.msis65 (S.msis.run A) + (S.outer C A +
    (1 / 2 ^ 321 + (linked F C Opens).success beyond ((front F n).run A)))
/-- The solver of MSIS for this run does not call its problem's hash, and it has the row and the quantum program of Lifted. The
other solvers are those of the real game. -/
def IdealCounts : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C n,
  let P := (solvers F C (linked F C Opens) n).msis
  (∀ A x, Asks (P.run A x) 0) ∧ ∀ (B : QuantumLister F (Reply F)) (q d h M : ℕ), B.Caps (isOracle F) 1 q d h →
    (∀ x, Law.Calls (!isOracle F ·) (B.shadow x) M) → ∀ a, let k := 2 ^ 23 * (M + 2) + 22 * n + 1 * h
    Proof.Solver.Lifts P (fun _ => false) B a 1 q d k 0 ∧
      World.rom.msis65 (P.run B.shadow) = Standard.wins Standard.msis P false B a k 0
end Graupel.Reshare.Strong.Generated
