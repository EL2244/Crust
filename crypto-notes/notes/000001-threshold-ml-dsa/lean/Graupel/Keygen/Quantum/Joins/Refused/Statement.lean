import Graupel.Keygen.Quantum.Joins.Statement.Resharing
import Graupel.Reshare.Refused.Statement.Generated
import Common.Threshold.Refused.Statement.Deaf
/-! # Graupel with no dealer, against quantum adversaries, when refused commands to reshare count for nothing

The later games of Statement/Forms and Statement/Resharing log each command to reshare. Beside T - 1 corrupt members one
refused command toward a committee that the model does not bear makes the key count as lost. Here these games are played
as they stand, and the solvers of key generation run them with the new goals. The bounds, premises and other limits are those
of Joins.Unforgeable and Moving.Unforgeable.

* With one committee, the parties refuse each such command and no step reads its old committee. The goal is read on the log
  in which it names a committee with no party and threshold 1 (Common/Threshold/Refused/Statement/Deaf), so nothing is left
  of the loss by commands. The inner bound is read behind the swap, which keeps no state and makes one call for each call.
* Across resharing, the goal is read on the log without refused requests, and the inner bound behind the sieve of
  Reshare/Refused/Statement/Generated, whose log and time are not counted (as written about 2 ^ 127 reads at 2 ^ 64
  moves, beside the hashes of its forecast). The loss that Reshare/Refused/Statement/Dealt
  names stays: beside t - 1 corrupt members, one honest member's first round toward a committee of the line at its threshold
  of corrupt machines still makes the key count as lost. No claim here states this loss for this game. The claim is for the variant with second ML-KEM keys.

Keygen/Joins/Refused has the classical bounds with one committee. Lists with one committee are not restated here. No claim
here names the solvers as quantum programs, counts their calls or ties these chances to Born's rule (Staged, FormSolvers,
Layered, Solvers and Played are not restated), none compares these chances with those of the games as they stand, and no
witness plays the loss or these wins. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Refused
open Classical Common Common.Threshold _root_.Graupel.Keygen.Joins
section
open Turns.Keys (outer machinery core)
open IdealKeygen (Correct)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (c : Count) (D : Type)
/-- Plain forgery, with the goal read on the log with voided commands. -/
def voiding : Keygen.Joins.Form E (scheme F T N) Tamper.Change Release.Entry (Forgery types) :=
  { plain F T N C with win l := (Release.goal F T N l).voided }
/-- The swap: the same call before the later game as it stands, where a command to reshare gets the void committee. -/
def swap := recast (F := (voiding F T N C).later T N C c D) (G := (plain F T N C).later T N C c D) fun
  | .inl (i, run, x) => .ask (.later (Sum.inl (i, run, voided (S := scheme F T N) x))) .ret
  | .inr z => .ask (.later (Sum.inr z)) .ret
variable {F T N C c D} in
def behind (B : Keygen.Joins.Ideal.Adversary ((voiding F T N C).later T N C c D)) :
    Keygen.Joins.Ideal.Adversary ((plain F T N C).later T N C c D) := fun t => (B t).via (swap F T N C c D)
/-- After the ideal key generation, the chance of this win is the chance behind the swap, which keeps the counts. -/
def Carries : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C c D (B : Keygen.Joins.Ideal.Adversary ((voiding F T N C).later T N C c D)),
  Keygen.Joins.Ideal.chance T N C _ B = Keygen.Joins.Ideal.chance T N C _ (behind B) ∧ ∀ q d h M, Acting B q d h M → Acting (behind B) q d h M
/-- The bound of Joins.Unforgeable. -/
def Unforgeable : Prop := Signing.Always fun c E F T N C => ∀ x ∈ generatorTerms, ∀ y ∈ Graupel.keyTerms, ∀ ε : ℝ, 0 ≤ ε → Correct E ε →
  ∀ R (J : Links.Joint (Program.setup T N C R)) loads,
  Within J loads ((voiding F T N C).signing T N C c J.late.Hist) .alone fun B q d h M => let A := (plain F T N C).staged (behind B)
    quantumBound (d * q + calls (q + h) M) ε (outer F T N C .ideal A) (machinery F T N C x .ideal A) (core F T N C y .ideal A)
end
open Reshare Reshare.Joins Moving
open Reshare.Strong (pointGoal Generated.onReal)
open Reshare.Refused (heeded Generated.sieve)
open IdealKeygen (Correct)
/-- The bounds of Moving.Unforgeable, plain and by points. -/
def Resharing : Prop := Reshare.Joins.Always fun c E _ _ F C => ∀ x ∈ generatorTerms, ∀ y ∈ Graupel.keyTerms, ∀ z ∈ kemTerms C, ∀ ε : ℝ,
  0 ≤ ε → Correct E ε → Fits C → let F' := rehashed F
  Moving.Secure F C c (heeded plainGoal) id (fun A₀ q d h M => let A := (Generated.sieve F' C).run A₀; quantumBound (d * q + calls (q + h) M) ε
    (Reshare.Joins.links F (z (AfterKeygen.kemCaller F' C A)) ((AfterKeygen.toCollision F' C).run A ()) fun level =>
      (Reshare.toPrf F' C level).run (AfterKeygen.caller F' C A) ())
    (AfterKeygen.Solver.staying F' C A + x ((AfterKeygen.Solver.generator F' C).run A ()))
    (2 ^ (1.21 : ℝ) * y ((AfterKeygen.Solver.forger F' C).run A))) ∧
  ∀ n, Moving.Secure F C c (heeded pointGoal) (Keygen.Joins.first n) fun A₀ q d h M => let A := (Generated.sieve F' C).run A₀; let S := Generated.onReal F' C n
    S.terms A x y (Reshare.Joins.links F (z ((S.capsules C).run A)) (S.collision.run A ()) fun level => (S.prf C level).run A ())
      (quantumBound (d * q + calls (q + (h + 11 * n)) M) ε)
end Graupel.Keygen.Quantum.Joins.Refused
