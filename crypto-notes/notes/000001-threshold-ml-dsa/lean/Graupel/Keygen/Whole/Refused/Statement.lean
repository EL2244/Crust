import Graupel.Keygen.Whole.Statement.Claim
import Common.Threshold.Refused.Statement.Staged
/-! # Graupel after its key generation, over the ideal engine: a command to reshare counts for nothing

The game logs a command to reshare, though each party refuses it and no step reads its old committee. Such commands
toward one committee that the model does not bear, in one session, make the key count as lost once they reach T together with the corrupt
parties. Here the goal is read on the log in which each command to reshare names, as its old committee, one with no
party and threshold 1, from which no move is agreed. On such a log a key is protected exactly if it was born and its
first committee has fewer than T corrupt parties (Common.Threshold.Refused.swap_plain). The bounds are those of the game
as it stands, at the adversary behind the swap of Common/Threshold/Refused/Statement/Staged, which keeps no state and
makes one call for each call. No witness in this folder plays the loss or a win of the stricter game.

The swap passes the calls of key generation on. Carries serves each classical bound on Whole.forge. No claim here covers
the quantum bound on Whole.forge, or the joined bounds. Keygen/Links/Refused, Keygen/Program/Dealerless/Refused, Keygen/Joins/Refused,
Keygen/Quantum/Joins/Refused and Reshare/Refused/Statement/Joins restate some of
these. -/
noncomputable section
namespace Graupel.Keygen.Whole.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
/-- Makes the call. A command to reshare gets an old committee with no party and threshold 1. -/
def pass : (x : Call T N F) → Prog (Call T N F) (Call.Ans T N F) (Call.Ans T N F x)
  | .inl (.step i run x) => call (R := Call.Ans T N F) (.inl (.step i run (voided x)))
  | x => call x
/-- The adversary behind the swap. -/
def swapped (A : Adversary T N C loads F) : Adversary T N C loads F := (swapBy (swapBeside (pass T N F))).run A
/-- The protocol of Whole.host, with the goal read on the voided log. -/
def strictHost : Host (Forgery types) := { host T N C loads F with
  last f s := (s.1.stored.isSome ∧ ·) <$> onOracle ((Graupel.Release.goal F T N s.2.2).voided f s.2.1) }
/-- The chance that A forges under a stored key, where a command to reshare counts for nothing. -/
def stricter (A : Adversary T N C loads F) : ℝ := (strictHost T N C loads F).chance N C A
/-- The bound of Graupel.Keygen.Whole.Main.unforgeable. -/
def Unforgeable : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (ε : ℝ) (A : Adversary T N C loads F) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Counted T N C loads F A qH M →
  let B := untied T N C loads F (swapped T N C loads F A)
  stricter T N C loads F A ≤ checks (qH + M) + price (bound (calls (qH + 3 * M) (M + 1)) ε (IdealKeygen.outer F T N C B)
    (IdealKeygen.machinery F T N C B) (IdealKeygen.core F T N C B))
/-- The stricter chance is the chance behind the swap, which keeps the counts. -/
def Carries : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (A : Adversary T N C loads F),
  stricter T N C loads F A = forge T N C loads F (swapped T N C loads F A) ∧
  ∀ qH M, Counted T N C loads F A qH M → Counted T N C loads F (swapped T N C loads F A) qH M
/-- The win is stricter: the stricter chance is at least the chance in the game as it stands. -/
def Stricter : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (A : Adversary T N C loads F),
  forge T N C loads F A ≤ stricter T N C loads F A
end Graupel.Keygen.Whole.Refused
