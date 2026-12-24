import Graupel.Reshare.Statement.ZeroRows
import Graupel.Statement.Costs
import Graupel.Statement.Reductions.Lifting
import Graupel.Statement.Resharing.Reductions
open Graupel.Proof
/-! # Graupel across resharing: the claim on true shares

The load test on the table is a condition of the claim, and no party of the model makes it. The claim is silent on a
committee with fewer than t honest parties, and on one in which an honest party has not stored, or has stored under
another name, whatever the others hold. The event is written with a search over all sets of t or more parties, and one
interpolation through the honest shares decides it. The term on ML-KEM is the game on many capsules. The counts of
capsules and keys and the step to IND-CCA (FromCca, Costs) are stated for unforgeability, and not for this claim. -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F)

/-- The value at 0 of the polynomial through the shares of the parties P of committee r. -/
def opened (core : Seat L → Core E L) (r : L.Place) (P : Finset Party) : RQ :=
  ∑ i ∈ P, lagrange P i • (core (r, i)).held.elim 0 (·.secrets.share)
/-- The table passes the test that a party makes when it loads it: at each slot, one of the three halves of the
encryptions of zero is not 0. All honest parties of some committee r hold shares under one name, and t r or more of them
open another value than the dealer's shares do. -/
def Forked (bad : Seat L → Prop) (table : Table) (core : Seat L → Core E L) : Prop :=
  ZeroRows.Spread (fun z => (zeroRow table z).2) ∧ ∃ (r : L.Place) (name : Digest),
    (∀ i : Party, i.val < L.n r → ¬ bad (r, i) → ∃ s ∈ (core (r, i)).held, s.secrets.handle = name) ∧
    ∃ P : Finset Party, L.t r ≤ #P ∧ (∀ i ∈ P, i.val < L.n r ∧ ¬ bad (r, i)) ∧ opened core r P ≠ opened core 0 {j | j.val < L.t 0}
/-- The chance that the adversary reaches such a state. Its output plays no part. -/
def fork : ℝ := (model F).adv (.random Oracles.dist) C (fun _ g => pure (Forked g.log.Corrupt g.log.pub.1 fun s => (g.state s).1)) A
/-- The last step of the reductions, which is lost unless the trace meets P. -/
def split (P : Trace E L → Prop) (_ : Forgery (types L kem.EK)) (g : Players F) : Prog Oracles Oracles.Ans Bool :=
  pure (decide (Forked g.log.Corrupt g.log.pub.1 g.core ∧ P g.trace))
/-- The terms on the hash, on ML-KEM and on the PRF, for the caller of the stores with this last step. -/
def channels : ℝ := let B := (players F C (split F (Apart F))).run A
  collision F ((toCollision F C).run A ()) +
  max 0 ((kems L kem true).chance ((toKem F C).run B) - (kems L kem false).chance ((toKem F C).run B)) +
  ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((toPrf F C level).run B ())
/-- The sizes of the committees. No bound on corrupt parties is asked. -/
def Sized (L : Line) : Prop := ∀ r : ℕ, 0 < L.t r ∧ L.t r ≤ L.n r ∧ L.n r ≤ 128
/-- True shares, against a classical adversary that makes qH oracle calls and sends M messages. -/
def TrueShares : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (A : Adversary F) (qH M : ℕ), Sized L → (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  fork F C A ≤ channels F C A + (qH + 2 * M + 5) / 2 ^ 233
/-- The same against a quantum adversary with q calls in superposition in d layers, h classical calls and M messages. -/
def QuantumTrueShares : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h M : ℕ),
  Sized L → B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  fork F C B.shadow ≤ channels F C B.shadow + (d * q + q + h + 2 * M + 5) / 2 ^ 230
/-- The reductions ask as those of the claim on unforgeability do: 2 ^ 9 calls to ML-KEM and 2 ^ 14 to the PRF for each
message. A quantum program stands for each, with one oracle call for each call in superposition. -/
def ShareCosts : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (M : ℕ),
  let P := players F C (split F (Apart F))
  (∀ A : Adversary F, (∀ x, Law.Calls (!Move.isOracle ·) (A x) M) → (∀ x, Asks ((toKem F C).run (P.run A) x) (2 ^ 9 * (M + 2))) ∧
    ∀ level, Asks ((toPrf F C level).run (P.run A) ()) (2 ^ 14 * (M + 2))) ∧
  ∀ (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h : ℕ),
    B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) → ∀ a,
    Solver.Lifts (P.comp (toKem F C)) (fun _ => false) B a 1 q d (2 ^ 15 * (M + 2) + 1 * h) (2 ^ 9 * (M + 2)) ∧
    ∀ level, Solver.Lifts (P.comp (toPrf F C level)) (fun _ => false) B a 1 q d (2 ^ 15 * (M + 2) + 1 * h) (2 ^ 14 * (M + 2))
end Graupel.Reshare
