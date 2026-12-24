import Graupel.Keygen.Joins.Statement.Flat
import Graupel.Keygen.Joins.Statement.Resharing
import Graupel.Keygen.Joins.Statement.Solvers
import Graupel.Keygen.Joins.Statement.Turns
/-! # The calls of each form, and of the adversaries that its bound names

The first claims give the counts k and l that Solvers and Committees ask of a later game. A goal by points runs the parties' picks again
from the log, so its calls grow with the log, no claim gives l for it, and Solvers says nothing of lists by points. A later game keeps its
further oracles in its state, where calls cost nothing, so each claim also gives the counts before that step. The last claims give the premise of the claims on costs that
each form has after the ideal key generation, at qH + 9 M calls and M + 1 messages. Work is not counted. -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Common Common.Threshold
open Turns Turns.Keys Turns.Keys.Strong
open Links.Joins (guessed)
section
variable {E : Evaluator} {Aux Mark O X Y α : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} (P : Joins.Form E S X Y α)
  (T N : ℕ) (C : Finset Party) (c : Joins.Count)
/-- A message costs the form 8,960 calls at most, and its last step l calls at most, if l is given. The second line also counts the calls
of the form's further oracles. -/
def Form.Light (l : Option ℕ) : Prop := ∀ D, (P.later T N C c D).Moves 8960 ∧ (∀ j ∈ l, (P.later T N C c D).Ends j) ∧
  (P.signing T N C c D).Moves 8960 ∧ ∀ j ∈ l, (P.signing T N C c D).Ends j
/-- Each adversary that the bound of Form.Secure names meets p at these counts. -/
def Form.Keeps (p : Player .ideal S X α → ℕ → ℕ → Prop) : Prop := ∀ R (J : Links.Joint (Program.setup T N C R)) loads,
  Links.Joins.Own.Always J loads (P.later T N C c J.late.Hist) fun _ L n _ _ B qH _ M _ _ =>
    ∀ g, p (P.staged (guessed L n B g)) (qH + 9 * M) (M + 1)
end
/-- The calls of the goal on n signatures. -/
def listed (n : ℕ) : Strong.Form → Option ℕ | .points => none | .more => some (4 * n)

/-- **The calls of Graupel, of form 0 and of tokens.** -/
def Light : Prop := ∀ (c : Joins.Count) (E : Evaluator) T N C,
  (∀ F : Primitives E, let W := OnRequest.rule F T N
    (plain F T N C).Light T N C c (some 4) ∧ ((plain F T N C).held W).Light T N C c (some 4) ∧
    ∀ form n, (lists F T N C form n).Light T N C c (listed n form) ∧ ((lists F T N C form n).held W).Light T N C c (listed n form)) ∧
  (∀ (F : Crew.Primitives E) Z, let W := Crew.Held.rule F Z
    (crews C F Z).Light T N C c (some 4) ∧ ((crews C F Z).held W).Light T N C c (some 4) ∧
    ∀ form n, (crewLists C F Z form n).Light T N C c (listed n form) ∧ ((crewLists C F Z form n).held W).Light T N C c (listed n form)) ∧
  ∀ (F : Turns.Whole.Primitives E) Z, (tokens C F Z (Turns.Whole.Pass.goal F Z) id).Light T N C c (some 4) ∧
    ∀ (form : Strong.Form) n, (tokens C F Z (form.goal F Z) (first n)).Light T N C c (listed n form)
/-- **The calls of the flat form.** The second line also counts its hash and the two matrices that a step reads. -/
def FlatLight : Prop := ∀ (E : Flat.Evaluator) (F : Flat.Primitives E) T N C D,
  (Flat.Tamper.Joins.later F T N C D).Moves 1794 ∧ (Flat.Tamper.Joins.later F T N C D).Ends 4 ∧
  (Flat.Tamper.Joins.signing F T N C D).Moves 1794 ∧ (Flat.Tamper.Joins.signing F T N C D).Ends 4
/-- **The calls of signing and resharing.** The second line also counts the oracle for weights. -/
def MovingLight : Prop := ∀ (c : Joins.Count) (E : Evaluator) L kem (F : Reshare.Prims E L (Reshare.Kem.CT kem)) C Λ,
  (∀ α win (out : α → α), (Reshare.Joins.later F C Λ c win out).Moves 8960) ∧ (Reshare.Joins.later F C Λ c Reshare.Joins.plainGoal id).Ends 4 ∧
  (∀ α win (out : α → α), (Reshare.Joins.moving F C Λ c win out).Moves 8960) ∧ (Reshare.Joins.moving F C Λ c Reshare.Joins.plainGoal id).Ends 4

/-- **The counts behind the bounds of Signing**, whole and on request. -/
def Signing.Keeps : Prop := Signing.Always fun c _ F T N C => let W := OnRequest.rule F T N
  (plain F T N C).Keeps T N C c (Keys.Bounded .ideal) ∧
  ((plain F T N C).held W).Keeps T N C c (fun A => Keys.Bounded .ideal ((Turns.Keys.OnRequest.relay F T N .ideal C).run A)) ∧
  ∀ form n, (lists F T N C form n).Keeps T N C c (Keys.Bounded .ideal) ∧
    ((lists F T N C form n).held W).Keeps T N C c fun A => Keys.Bounded .ideal ((Plain.relay F T N .ideal C).run A)
/-- **The counts behind the bounds for form 0.** -/
def Crews.Keeps : Prop := Crews.Always fun c _ F Z C => let W := Crew.Held.rule F Z; let t := Z.f + 1
  (crews C F Z).Keeps t Z.N C c (Keys.Bounded .ideal) ∧
  ((crews C F Z).held W).Keeps t Z.N C c (fun A => Keys.Bounded .ideal ((FormZero.relay F Z .ideal C).run A)) ∧
  ∀ form n, (crewLists C F Z form n).Keeps t Z.N C c (Keys.Bounded .ideal) ∧
    ((crewLists C F Z form n).held W).Keeps t Z.N C c fun A => Keys.Bounded .ideal ((Zero.relay F Z .ideal C).run A)
/-- **The counts behind the bounds for tokens.** -/
def Tokens.Keeps : Prop := Tokens.Always fun c _ F Z C => (tokens C F Z (Turns.Whole.Pass.goal F Z) id).Keeps (Z.f + 1) Z.N C c (Keys.Bounded .ideal) ∧
  ∀ (form : Strong.Form) n, (tokens C F Z (form.goal F Z) (first n)).Keeps (Z.f + 1) Z.N C c (Keys.Bounded .ideal)
/-- **The counts behind the bound for the flat form.** -/
def FlatKeeps : Prop := ∀ (E : Flat.Evaluator) (F : Flat.Primitives E) T N C, Flat.Tamper.Seeds.Blind E →
  ∀ R (J : Links.Joint (Program.setup T N C R)) loads,
  Links.Joins.Own.Always J loads (Flat.Tamper.Joins.later F T N C J.late.Hist) fun _ L n _ _ B qH _ M _ _ =>
    ∀ g, Flat.Tamper.Few (onBelow (onBelow Move.isOracle)) (Flat.Tamper.Joins.staged (guessed L n B g)) (qH + 9 * M) (M + 1)
/-- **The counts behind the bounds across resharing.** -/
def MovingKeeps : Prop := Reshare.Joins.Always fun c E L kem F C =>
  let Keeps {α : Type} (win : Reshare.Strong.Win E L kem α) (out : α → α) :=
    ∀ R (J : Links.Joint (Program.setup (L.t 0) (L.n 0) (Reshare.bad C 0) R)) loads,
    Links.Joins.Own.Always J loads (Reshare.Joins.later F C J.late c win out) fun _ L n _ _ B qH _ M _ _ => ∀ g y,
      let A := Reshare.Joins.staged (guessed L n B g) y
      Law.Calls (Reshare.AfterKeygen.isOracle _) A (qH + 9 * M) ∧ Law.Calls (!Reshare.AfterKeygen.isOracle _ ·) A (M + 1)
  Keeps Reshare.Joins.plainGoal id ∧ ∀ n, Keeps Reshare.Strong.pointGoal (first n)
end Graupel.Keygen.Joins
