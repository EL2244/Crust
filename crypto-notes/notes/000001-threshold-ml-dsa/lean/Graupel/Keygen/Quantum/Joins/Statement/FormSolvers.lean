import Graupel.Keygen.Quantum.Joins.Statement.Forms
/-! # The solvers in the bounds for plain forgery and for lists are named quantum programs

Each solver runs the reduction of Lowers for one guess of the session, then the step to the game with stages, and then a reduction of the
signing bound. The rows have the form of Ideal.Rows and of Graupel.Turns.Keys.Strong.Plain.Lifted, with the limits that these name. At 2 ^ 64
moves each solver makes about 2 ^ 98 classical calls of its own, and the solver against the PRF calls its challenger 2 ^ 78 times. At this
count the step to the published form of SelfTargetMSIS would add 2 ^ (-58) to the advantage of each solver, one for each session. The half of each row on the usual model of queries needs a finite
code for the answers of all oracles. Coded gives it for the reduction, and no claim here for the solvers behind it. Work is not counted. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Common Common.Threshold Common.Channels Links MoulinUnaided _root_.Graupel.Keygen.Joins
open Turns.Keys (terms View Reply)
open Turns.Keys.Strong (Plain.Above Plain.solver Plain.keyed Plain.colliding Plain.opening Plain.circling Plain.generating Plain.locking Plain.forging)
open Proof.Solver (capped served)
open Program.Quantum (Counts)
section
variable {E : Evaluator} (T N : ℕ) (C : Finset Party) {Aux Mark O X Y α : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO}
  (P : Keygen.Joins.Form E S X Y α) (c : Count)
/-- For each guess of the session, the layer D from all rounds to the game with stages makes the adversary that Secure names, and p holds of D. -/
def Behind (p : ∀ (I Q : Type) (R : Q → Type), Layer I R α (View S) (Reply .ideal (Move.Reply (S := S)) X) α →
    _root_.Quantum.Attacker I Q R α → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ R (J : Joint (Program.setup T N C R)) loads Q L n (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
    (party : Fin σ.U → Fin N) G g (𝒜 : Attacker loads (P.signing T N C c J.late.Hist) P.oracles Q κ σ) q d h M, Counts 𝒜 mark q d h M →
    let D := (Layers.guessed loads (P.signing T N C c J.late.Hist) P.oracles Q L n party G g).comp (staging T N C P c J.late.Hist)
    D.run 𝒜.shadow = P.staged (guessed L n (left party G 𝒜.shadow) g) ∧ p _ _ _ D 𝒜 q d h M
end
/-- The solvers for lists of n signatures behind the layer D. A routine makes at most two calls, and at most one call of the forger's routine
goes to the hash of its problem. Each solver makes at most k classical calls of its own, and the solver against the PRF calls its challenger at
most p times. The last clause covers the solvers of LWE, MLWE and SelfTargetMSIS. -/
def ListRows {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (form : Turns.Keys.Strong.Form) (n : ℕ) {I Q α : Type} {R : Q → Type}
    (D : Layer I R α (Given E) (Reply .ideal (Graupel.Moves F T N) Tamper.Change) Graupel.Many) (𝒜 : _root_.Quantum.Attacker I Q R α)
    (q d h k p : ℕ) : Prop :=
  let P := Turns.Keys.Strong.Plain.first F T N .ideal n form
  let Row {I Q α : Type} {R : Q → Type} (L : Plain.Above F T N .ideal Graupel.Many I R α) (o : Bool) (m : ℕ) : Prop :=
    ∀ a, Proof.Solver.Lifts (D.comp L) (fun _ => o) 𝒜 a 2 q d (k + 2 * h) m
  let f := D.comp (Plain.forging F T N .ideal C P)
  Row (Plain.solver F T N .ideal C n form) false 0 ∧ Row (Plain.keyed F T N .ideal C P) false p ∧ Row (Plain.colliding F T N .ideal C P) false 0 ∧
  Row (Plain.opening F T N .ideal C P) false 1 ∧ Row (Plain.circling F T N .ideal C P) false 1 ∧
  Row (Plain.generating F T N .ideal C P) false (2 ^ 64) ∧ (∀ i, Row (Plain.locking F T N .ideal C P i) false (2 ^ 60 * 768 * 64)) ∧
  Row (Plain.forging F T N .ideal C P) true 0 ∧
  (∀ a j m, (capped (served f 𝒜) (fun _ => true) a j m).Meets (fun _ => false) (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
  Standard.Solved f (D.comp (Plain.generating F T N .ideal C P)) 𝒜 q d (k + 2 * h)
/-- **The solvers of Unforgeable and of Lists.** -/
def FormSolvers : Prop := Signing.Always fun c _ F T N C =>
  Behind T N C (plain F T N C) c (fun _ _ _ D 𝒜 q d h M => Ideal.Rows (T := T) (N := N) C F D 𝒜 2 q d h (2 ^ 33 * (M + 2)) (2 ^ 14 * (M + 3))) ∧
  ∀ form n, Behind T N C (lists F T N C form n) c fun _ _ _ D 𝒜 q d h M =>
    ListRows F T N C form n D 𝒜 q d h (2 ^ 34 * (M + 2) + 2 * form.calls * n) (2 ^ 14 * (M + 3))
end Graupel.Keygen.Quantum.Joins
