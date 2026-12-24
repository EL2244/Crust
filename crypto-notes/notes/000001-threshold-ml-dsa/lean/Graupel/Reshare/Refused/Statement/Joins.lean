import Graupel.Reshare.Refused.Statement.Generated
import Graupel.Keygen.Joins.Statement.Resharing
/-! # Graupel across resharing after all rounds of key generation, when a refused request to reshare counts for nothing

The later game of Keygen/Joins/Statement/Resharing is played as it stands, and its goal is read on the log without refused
requests. The bounds, premises and limits are those of Joins.Unforgeable. They are read at the adversary of that claim
behind the sieve of Generated, which keeps its counts of calls. As there, the claim is for classical adversaries and for the
variant of the protocol with a second ML-KEM key at each place of the first committee. The loss that Dealt names stays. No
claim here says what is left of the loss in this game, or compares its two chances. -/
noncomputable section
namespace Graupel.Reshare.Refused.Joins
open Classical Finset Function Common Common.Threshold Graupel.Keygen.Joins Graupel.Reshare.Joins
open Strong (pointGoal Generated.onReal)
open IdealKeygen (Correct)

/-- The bounds of Joins.Unforgeable, plain and by points, for each choice of the terms on the generator, the key and ML-KEM. -/
def Unforgeable : Prop := Always fun c E _ _ F C => ∀ x ∈ generatorTerms, ∀ y ∈ Turns.Keys.classicalTerms, ∀ z ∈ kemTerms C, ∀ ε : ℝ,
  0 ≤ ε → Correct E ε → Fits C → let F' := rehashed F
  Secure F C c (heeded plainGoal) id (fun A qH M => let A' := (Generated.sieve F' C).run A; bound (calls qH M) ε
    (Joins.links F (z (AfterKeygen.kemCaller F' C A')) ((AfterKeygen.toCollision F' C).run A' ()) fun level =>
      (toPrf F' C level).run (AfterKeygen.caller F' C A') ())
    (AfterKeygen.Solver.staying F' C A' + x ((AfterKeygen.Solver.generator F' C).run A' ()))
    (2 ^ (1.21 : ℝ) * y ((AfterKeygen.Solver.forger F' C).run A'))) ∧
  ∀ n, Secure F C c (heeded pointGoal) (Keygen.Joins.first n) fun A qH M =>
    let A' := (Generated.sieve F' C).run A; let S := Generated.onReal F' C n
    S.terms A' x y (Joins.links F (z ((S.capsules C).run A')) (S.collision.run A' ()) fun level => (S.prf C level).run A' ())
      (bound (calls (qH + 11 * n) M) ε)
end Graupel.Reshare.Refused.Joins
