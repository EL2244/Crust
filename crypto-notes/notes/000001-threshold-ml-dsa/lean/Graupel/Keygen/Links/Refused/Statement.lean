import Graupel.Keygen.Links.Statement.Claim
import Common.Threshold.Refused.Statement.Staged
/-! # Graupel after its key generation on real messages, over the ideal engine: a command to reshare counts for nothing

The game logs a command to reshare, though each party refuses it and no step reads its old committee. Such commands
toward one committee that the model does not bear, in one session, make the key count as lost once they reach T together
with the corrupt parties. Here the goal is read on the log in which each command to reshare names, as its old committee,
one with no party and threshold 1, from which no move is agreed. On such a log a key is protected exactly if it was born
and its first committee has fewer than T corrupt parties (Common.Threshold.Refused.swap_plain). The bounds are those of
the game as it stands, at the adversary behind the swap of Common/Threshold/Refused/Statement/Staged, which keeps no state
and makes one call for each call. Each such command still uses its run number and counts as a message. No witness in this
folder plays the loss or a win of the stricter game.

The swap passes the orders of key generation and the calls of streams and of G on. Carries serves each bound on
Links.forgery. No claim here covers many sessions, or the joined bounds of Links/Joined and Links/Own. -/
noncomputable section
namespace Graupel.Keygen.Links.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused Whole
variable (Λ : Tools) (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
/-- Makes the call. A command to reshare gets an old committee with no party and threshold 1. -/
def pass : (x : Call Λ T N F) → Prog (Call Λ T N F) (Call.Ans Λ T N F) (Call.Ans Λ T N F x)
  | .inl (.step i run x) => call (R := Call.Ans Λ T N F) (.inl (.step i run (voided x)))
  | x => call x
/-- The protocol of Links.wire, with the goal read on the voided log. -/
def strictWire : Host (Forgery types) := { wire Λ T N C loads F with
  last f s := ((∃ i, (s.1.1 i).round = 32) ∧ ·) <$>
    ((Graupel.Release.goal F T N s.1.2.2).voided f s.1.2.1).via fun x => .ask (.inl (.inl (.inl x))) .ret }
variable {Λ T N C loads F} (A : Adversary Λ T N C loads F)
/-- The adversary behind the swap. -/
def swapped : Adversary Λ T N C loads F := (swapBy (swapBeside (pass Λ T N F))).run A
/-- Links.forgery, where a command to reshare counts for nothing. -/
def stricter : ℝ := keyed (Λ := Λ) ((strictWire Λ T N C loads F).game N C A) (.random Public.dist)
/-- The bound of Graupel.Keygen.Links.Main.unforgeable. -/
def Unforgeable : Prop := Always fun _ T N C loads E F A qH q M => ∀ ε : ℝ, T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε →
  IdealKeygen.Blind E → IdealKeygen.Correct E ε → let B := untied T N C loads F (simulate T N C F (swapped A))
  stricter A ≤ checks (qH + 4 * M) + price (bound (calls (qH + 6 * M) (M + 1)) ε (IdealKeygen.outer F T N C B)
    (IdealKeygen.machinery F T N C B) (IdealKeygen.core F T N C B)) + guesses q M + keyTerms (swapped A)
/-- The stricter chance is the chance behind the swap, which keeps the counts, and at least the chance in the game as it stands. -/
def Carries : Prop := ∀ (Λ : Tools) T N C loads (E : Evaluator) (F : Primitives E) (A : Adversary Λ T N C loads F),
  stricter A = forgery (swapped A) ∧ forgery A ≤ stricter A ∧ ∀ qH q M, Counted A qH q M → Counted (swapped A) qH q M
end Graupel.Keygen.Links.Refused
