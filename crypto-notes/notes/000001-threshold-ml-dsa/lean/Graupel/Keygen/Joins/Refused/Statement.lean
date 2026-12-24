import Graupel.Keygen.Joins.Statement.Signing
import Common.Threshold.Refused.Statement.Deaf
/-! # Graupel with no dealer and one committee: a command to reshare counts for nothing

The later games of Statement/Signing log a command to reshare, though each party refuses it and no step reads its old
committee. So one such command to a party that has stored, toward a committee that the model does not bear and beside T - 1
corrupt members, makes the key count as lost (the count at a release asks for T honest parties). Here these games are played as they stand, and each goal is read on the log in which such a command names, as
its old committee, one with no party and threshold 1 (Common/Threshold/Refused/Statement/Deaf). On such a log a key is
protected exactly if it was born and its committee has fewer than T corrupt parties (swap_plain there), so nothing is left
of the loss by commands. The bounds, premises and other limits are those of Signing.Unforgeable and Signing.Lists. The solvers of
key generation run the later game with this goal, so they differ from those of these claims. The inner bounds are
read behind the swap, which keeps no state and makes one call for each call.

Form 0, tokens and the flat form after key generation are not restated. Reshare/Refused/Statement/Joins has resharing, and
Keygen/Quantum/Joins/Refused has plain forgery against quantum adversaries. No claim here compares the chance of this win
with the chance in the game as it stands, no witness plays the loss or this win, and the claims on the calls of the solvers
(Light, Keeps, Solvers) are not restated. -/
noncomputable section
namespace Graupel.Keygen.Joins.Refused
open Classical Finset Function Common Common.Threshold
open Turns.Keys (terms Player classicalTerms outer machinery core)
open Turns.Keys.Strong (Plain.limit Plain.relay)
open IdealKeygen (Correct)
section
variable {E : Evaluator} (T N : ℕ) (C : Finset Party) {Aux Mark O X Y α : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO}
  (P : Form E S X Y α) (c : Count)
/-- The form with its goal read on the log with voided commands. -/
def voiding : Form E S X Y α := { P with win l := (P.win l).voided }
/-- The swap: the same call before the later game as it stands, where a command to reshare gets the void committee. -/
def swap (D : Type) : (x : Ideal.Call ((voiding P).later T N C c D)) → Prog (Ideal.Call (P.later T N C c D)) (Ideal.Call.Ans _) x.Ans
  | .later (.inl (i, run, x)) => .ask (.later (Sum.inl (i, run, voided x))) .ret
  | .later (.inr z) => .ask (.later (Sum.inr z)) .ret
  | .oracle z => .ask (.oracle z) .ret | .choose h => .ask (.choose h) .ret | .name d => .ask (.name d) .ret
  | .store i => .ask (.store i) .ret
variable {T N C P c} in
def behind {D : Type} (B : Ideal.Adversary ((voiding P).later T N C c D)) : Ideal.Adversary (P.later T N C c D) :=
  fun t => (B t).via (swap T N C P c D)
/-- After the ideal key generation, the chance of this win is the chance behind the swap, which keeps the counts. -/
def Carried : Prop := ∀ D (B : Ideal.Adversary ((voiding P).later T N C c D)),
  Ideal.chance T N C _ B = Ideal.chance T N C _ (behind B) ∧ ∀ qH M, Ideal.Counted B qH M → Ideal.Counted (behind B) qH M
/-- Form.Secure for this goal, with the bound b read behind the swap. -/
def Secure (b : Player .ideal S X α → ℕ → ℕ → ℝ) : Prop := ∀ R (J : Links.Joint (Program.setup T N C R)) loads,
  Links.Joins.Own.Within J loads (F := (voiding P).later T N C c J.late.Hist) fun B => b (P.staged (behind B))
end
/-- The swap carries plain forgery and lists, whole and on request. -/
def Carries : Prop := ∀ c (E : Evaluator) (F : Primitives E) T N C, let W := OnRequest.rule F T N
  Carried T N C (plain F T N C) c ∧ Carried T N C ((plain F T N C).held W) c ∧
  ∀ form n, Carried T N C (lists F T N C form n) c ∧ Carried T N C ((lists F T N C form n).held W) c
/-- The bounds of Signing.Unforgeable. -/
def Unforgeable : Prop := Signing.Always fun c E F T N C => ∀ x ∈ generatorTerms, ∀ y ∈ classicalTerms, ∀ ε : ℝ, 0 ≤ ε → Correct E ε →
  let b (A : Turns.Keys.Forger F T N .ideal) (qH M : ℕ) :=
    bound (calls qH M) ε (outer F T N C .ideal A) (machinery F T N C x .ideal A) (core F T N C y .ideal A)
  Secure T N C (plain F T N C) c b ∧
  Secure T N C ((plain F T N C).held (OnRequest.rule F T N)) c fun A => b ((Turns.Keys.OnRequest.relay F T N .ideal C).run A)
/-- The bounds of Signing.Lists. -/
def Lists : Prop := Signing.Always fun c E F T N C => ∀ x ∈ generatorTerms, ∀ y ∈ classicalTerms, ∀ ε : ℝ, 0 ≤ ε → Correct E ε →
  ∀ form n, let b (A : Turns.Keys.Strong.Plain.Caller F T N .ideal Many) (qH M : ℕ) :=
    Plain.limit F T N .ideal C form n x y (bound (calls (qH + form.calls * n) M) ε) A
  Secure T N C (lists F T N C form n) c b ∧
  Secure T N C ((lists F T N C form n).held (OnRequest.rule F T N)) c fun A => b ((Plain.relay F T N .ideal C).run A)
end Graupel.Keygen.Joins.Refused
