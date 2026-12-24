import Graupel.Statement.Challengers
import Graupel.Statement.IdealKeygen.Claim
import Graupel.Statement.Tamper.Release.Costs
/-! # Graupel after the ideal key generation: the calls of the reductions

Lean counts calls, and no gates, time or memory. The counts are those of Tamper.Release.Costs, and so is the work that lies
outside the counts, with these additions. At the choice, the reductions to the PRF, to the hash, to ring-LWE under the
opening key and to circular security draw Γ at the moved centre, draw once from the sampler that the adversary names, and
form the halves c0. The solvers of the generator and of the lock draw Γ at the change. The sampler is a law here and no
program. So no claim counts its work, and these four terms have content only where the sampler is code. All reductions read the
centre, a real vector. -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Finset Common Common.Threshold
open Common (Layer)
open Graupel.Proof.Two
open Graupel.Proof.Solver (Lifts capped served)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- The calls of each reduction to its problem, for an adversary with at most qH calls of oracles and M messages. The
choice and the change count as messages. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) (qH M : ℕ),
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) →
  Asks ((toPrf F T N C).run A ()) (2 ^ 14 * (M + 2)) ∧
  Asks (toOpening.run (central F T N C A) ()) 1 ∧
  Asks (toCircular.run (central F T N C A) ()) 1 ∧
  Asks (toBlocks.run (tableless F T N C A) ()) (2 ^ 64) ∧
  (∀ m, Asks ((Lock.reduction (Sign.setup caps engine) m).run (toLock.run (freshBlocks F T N C A)) ()) (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks (toForger.run (freshBlocks F T N C A) x) (qH + 2 ^ 23 * (M + 2))

namespace Solver
/-! ## The reductions as single layers -/
/-- Down to the game with one ideal signer. -/
def central := ((((toWide F T N C).comp (control F T N C)).comp (toHanded F T N C)).comp (toHeld E T N C)).comp (toSign E T N C)
/-- Down to the game with a uniform table. -/
def tableless := (central F T N C).comp toCore
/-- Down to the game with fresh blocks. -/
def freshBlocks := (tableless F T N C).comp toInner
/-- The solver of ring-LWE under the opening key. -/
def opening := (central F T N C).comp toOpening
/-- The solver of circular security. -/
def circular := (central F T N C).comp toCircular
/-- The reduction to the generator. -/
def generator := (tableless F T N C).comp toBlocks
/-- The solver of the lock's problem for lock secret m. -/
def lock (m : Fin 5) := ((freshBlocks F T N C).comp toLock).comp (Lock.reduction (Sign.setup caps engine) m)
/-- The key-only forger. -/
def forger := (freshBlocks F T N C).comp toForger
set_option exponentiation.threshold 600 in
/-- The layers give the terms that the bounds name. -/
def Named : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  machinery F T N C A = advantage openingLwe ((opening F T N C).run A ()) +
    advantage IdealKeygen.circular ((circular F T N C).run A ()) + advantage Graupel.generator ((generator F T N C).run A ()) +
    ∑ m, advantage lockLwe ((lock F T N C m).run A ()) ∧
  core F T N C A = 2 ^ (1.21 : ℝ) * World.rom.nma65 true ((forger F T N C).run A)
/-- The counts of each reduction as a quantum program, in the form of the claim of the same name in Solvers. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C
  (B : Quantum.Attacker (Given E) (Call F T N) (Reply F T N) (Forgery types)) (q d h M : ℕ),
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) →
  let Row {I Q α : Type} {R : Q → Type} (L : Layer (Given E) (Reply F T N) (Forgery types) I R α) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts L (fun _ => o) B a k q d (2 ^ 23 * (M + 2) + k * h) m
  Row (toPrf F T N C) false 1 (2 ^ 14 * (M + 2)) ∧ Row (toCollision F T N C) false 1 0 ∧ Row (opening F T N C) false 2 1 ∧
  Row (circular F T N C) false 2 1 ∧ Row (generator F T N C) false 2 (2 ^ 64) ∧
  (∀ m, Row (lock F T N C m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (forger F T N C) true 2 0 ∧
  ∀ a n m, (capped (Proof.Solver.served (forger F T N C) B) (fun _ => true) a n m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0
/-- The games of the two problems on the table can host these programs. -/
def Hosts : Prop := ∀ b, Graupel.Solver.Hosted (openingLwe b) ∧ Graupel.Solver.Hosted (IdealKeygen.circular b)
end Solver
end Graupel.IdealKeygen
