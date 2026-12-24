import Graupel.Reshare.Strong.Statement.Solvers
import Graupel.Statement.Strong.Release.Layers
/-! # Graupel across resharing from a dealt key: the strong form by points

This is the notion of Theorem 1 in proofs/graupel-strong.md, in the game of Resharing.Release. The key is dealt and then moves
along a line of committees. The adversary lists signatures on one message. It wins if the list holds a valid signature at a
point that no released attempt picked, in any committee on the key's line, or two different valid signatures at one point.
Theorem 2 of that file states this form across resharing after key generation, which Generated follows. The file has no such theorem for a dealt key.

The bound is the advantage against MSIS plus the bound of Resharing.Release, over other reductions, at 11 more calls of the
hash for each listed signature. The premises, the caps, the floor ε + 2 ^ (-136.6) and the limits are those of
Resharing.Release and of Strong.Release.Points. An evaluator that passes no block meets the premise. A release is read under
the dealt shares, so the shares of a later committee may open another value, and an attempt can then excuse its point with no
signature in reach. The excuse is for attempts, up to 56 for each request and in each committee on the line, since old shares
are kept, and a release does not fix which signature comes out. The term outer holds a game on many ML-KEM keys and capsules,
which is no published problem, and FromCca prices it. With all advantages at zero, ε = 2 ^ (-131), 2 ^ 64 messages and lists
of up to 2 ^ 61 signatures, the bound is under 2 ^ (-125.85) at 2 ^ 128 oracle calls, and the quantum bound is under
2 ^ (-123.85) at q = d = 2 ^ 64 with up to 2 ^ 115 classical calls (computed).

Not covered: the one-more form, the list by hashes, the form with marks, a key from seeds, shares on request, adaptive
corruption, committees that are named during the game, and erasure. The controls are in Witness/Spec. -/
noncomputable section
namespace Graupel.Reshare.Strong.Dealt
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Two
open Graupel.Release (Marks.toOpening Marks.toCircular Marks.toBlocks Marks.toLock Marks.toForger)
open Graupel.Reshare.Release (Entry)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))

/-! ## The game -/
/-- A rule gives the entries that a move adds to the record, from the dealer's keys and the machines before the move. -/
abbrev Rule := Keys → (Seat L → Core E L) → (x : Move (scheme F)) → x.Reply → List (Entry L)
/-- A true release, read from the ciphertexts under the dealt shares. -/
def onCiphertexts : Rule F := fun _ => Release.entries F
/-- A true release, read in the clear. -/
def inClear : Rule F := Release.clearEntries F
/-- Each last message is noted, so each answered attempt counts. -/
def answered : Rule F := AfterKeygen.entries F Tamper.Release.Answered
/-- The run of Resharing.Release. The state holds the dealer's keys, the machines with the log, and the record. -/
def course (e : Rule F) : Course F (Moves F) where
  σ := Keys × Config (scheme F) × List (Entry L)
  start k κ x := let state (s : Seat L) := (cores F k.1 κ.table x s, k.2 s, k.1)
    (((κ.table, k.1), fun i => if i ∈ C then some (state i) else none), κ, ⟨⟨(κ.table, k.1), C.toList.map .corrupt⟩, state, ()⟩, [])
  answer x g := (fun r => (r.1, g.1, r.2, e g.1 (fun s => (g.2.1.state s).1) x r.1 ++ g.2.2)) <$> (model F).answer x g.2.1
  ended g := some ⟨F, g.2.1.log, g.2.2⟩
/-- The chance that A lists a valid signature at a point that no released attempt picked, or two different valid signatures at
one point. -/
def forge (e : Rule F) (A : Lister F (Moves F)) : ℝ := (course F C e).success pointGoal A

/-! ## The solvers -/
/-- A call of the hash of FIPS 204. -/
def hash (y : Bytes) : Prog (Move (scheme F)) (Moves F) Out := call (Move.oracle (S := scheme F) (.inl (.H y)))
/-- The first layers. -/
def front (n : ℕ) := (sifting F n (hash F)).comp (packing F n (hash F))
set_option exponentiation.threshold 600 in
/-- The layers from the first ones down to the ideal signer are those of Resharing.Release, and the solvers that play the ideal
signer are those of Strong.Release.Layers. -/
def solvers (n : ℕ) : Solvers F (Moves F) where
  msis := (sifting F n (hash F)).comp ((course F C (onCiphertexts F)).toMsis n)
  collision := (front F n).comp (toCollision F C)
  stores := (front F n).comp (Release.noting F C (verdict F (Apart F)))
  opening := ((front F n).comp (Release.Solver.central F C)).comp Marks.toOpening
  circular := ((front F n).comp (Release.Solver.central F C)).comp Marks.toCircular
  generator := ((front F n).comp (Release.Solver.tableless F C)).comp (Marks.toBlocks caps engine)
  lock m := (((front F n).comp (Release.Solver.freshBlocks F C)).comp (Marks.toLock caps engine)).comp
    (Lock.reduction (Sign.setup caps engine) m)
  forger := ((front F n).comp (Release.Solver.freshBlocks F C)).comp (Marks.toForger caps engine)
  openingGame := openingLwe
  circularGame := Graupel.circular

/-! ## The claims -/
section
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
/-- Against a classical adversary, where x prices the solver of the generator and y the key-only forger. -/
def UnforgeableWith : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
  (A : Lister F (Moves F)) (qH M n : ℕ), Fits C → 0 ≤ ε → E.Correct ε → Bounded Move.isOracle A qH M n →
  let S := solvers F C n
  forge F C (onCiphertexts F) A ≤ S.terms A x y (S.outer C A) (bound (calls (qH + 11 * n) M) ε)
/-- The same in the quantum random oracle model. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableWith : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
  (B : QuantumLister F (Moves F)) (q d h M n : ℕ), Fits C → 0 ≤ ε → E.Correct ε → QuantumBounded Move.isOracle B q d h M n →
  let S := solvers F C n
  forge F C (onCiphertexts F) B.shadow ≤
    S.terms B.shadow x y (S.outer C B.shadow) (quantumBound (d * q + calls (q + (h + 11 * n)) M) ε)
end
/-- The two bounds, with the generator's own problem and key-only forgery against the stock verifier of ML-DSA-65. -/
def Unforgeable : Prop := UnforgeableWith (advantage generator) (World.rom.nma65 true)
def QuantumUnforgeable : Prop := QuantumUnforgeableWith (advantage generator) (World.rom.nma65 true)
/-- Each choice of the two terms, classical and quantum, and the stock signer for classical adversaries. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y ∧ QuantumUnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
/-- The counts on ciphertexts and in the clear differ by ε at most, so the bounds hold in the clear at ε more. -/
def InClear : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Lister F (Moves F)) ε,
  Fits C → 0 ≤ ε → E.Correct ε → |forge F C (inClear F) A - forge F C (onCiphertexts F) A| ≤ ε
/-- The count by answered attempts lies below both counts. -/
def Answered : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Lister F (Moves F)),
  ∀ e ∈ [onCiphertexts F, inClear F], forge F C (answered F) A ≤ forge F C e A
/-- The counts of the solvers, and the step to one capsule. -/
def Costs : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C n, (solvers F C n).Costs Move.isOracle C n
def Lifted : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C n, (solvers F C n).Lifted Move.isOracle C n
def FromCca : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C n, (solvers F C n).FromCca C
end Graupel.Reshare.Strong.Dealt
