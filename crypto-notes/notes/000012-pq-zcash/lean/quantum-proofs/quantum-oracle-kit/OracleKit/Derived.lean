import OracleKit.Notions
/-! Notions built from those of the model: keyed rows, open calls, classical runs, halting, separate budgets. Definitions only. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit

/-- Two probabilities, and their square roots, differ by at most Δ. -/
def Near (p q Δ : ℝ) : Prop := |p - q| ≤ Δ ∧ |√p - √q| ≤ Δ
/-- The uniform distribution. -/
def unif (Ω : Type) [Fintype Ω] [Nonempty Ω] : Dist Ω :=
  ⟨fun _ => 1 / Fintype.card Ω, fun _ => by positivity, by simp⟩

variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]
section keyed
variable {K Ms : Type} [Fintype Ms] {U : ℕ} (row : K × Ms ↪ X)
/-- The functions H(k u, ·). -/
def rows (k : Fin U → K) (H : X → Y) : Fin U → Ms → Y := fun u m => H (row (k u, m))
/-- The points in the rows of the keys. -/
def rowSet (k : Fin U → K) : Finset X := {x | ∃ u m, row (k u, m) = x}
end keyed

namespace Prog
/-- q holds at every leaf. -/
def Ends (q : Cfg X Y M C n T → Prop) : Prog X Y M C n T → Cfg X Y M C n T → Prop
  | stop, c => q c
  | step o k, c => ∀ e, (k e).Ends q (c.next o e)
/-- P, and then Q. -/
def andThen : Prog X Y M C n T → Prog X Y M C n T → Prog X Y M C n T
  | stop, Q => Q
  | step o k, Q => step o fun e => (k e).andThen Q
/-- An open call at x: copy register j, ask x there, copy it again, and go on with the difference, or with no if the
counter refuses. -/
def ask (x : X) (j : Fin n) (k : Y → Prog X Y M C n T) (no : Prog X Y M C n T) : Prog X Y M C n T :=
  step (.read Y (·.2.2 j)) fun a => step (.round fun _ i => if i = j then some x else none) fun
    | true => step (.read Y (·.2.2 j)) fun b => k (b - a)
    | false => no
end Prog
/-- The verifier reads two points, calls the oracle on them, and labels the history with the two pairs. -/
def check (out : St Y M n T → X × X) (j : Fin n) : Prog X Y M (Finset (X × Y)) n T :=
  .step (.read _ out) fun q => .ask q.1 j (fun y => .ask q.2 j (fun y' => .step (.note {(q.1, y), (q.2, y')}) fun _ => .stop)
    (.step (.note ∅) fun _ => .stop)) (.step (.note ∅) fun _ => .stop)
/-- The second program is the first, halted before some steps with a label in bad. -/
inductive Halts (bad : C → Prop) : Prog X Y M C n T → Prog X Y M C n T → Prop
  | stop : Halts bad .stop .stop
  | halt (P) {l} : bad l → Halts bad P (.step (.note l) fun _ => .stop)
  | step (o) {k k'} : (∀ e, Halts bad (k e) (k' e)) → Halts bad (.step o k) (.step o k')

variable [Inhabited M] [Inhabited C]
/-- Every unitary of the attacker permutes the basis states. -/
def Prog.Classic (P : Prog X Y M C n T) : Prop :=
  P.All (fun _ o => ∀ V h, o = .act V h → ∀ c, ∃ σ : Equiv.Perm (M × (Fin n → Y)), ∀ v, V c *ᵥ v = v ∘ σ) .start
variable (P : Prog X Y M C n T) (H' : X → Y)
/-- The mean number of inputs in the rounds at the nodes that satisfy who. -/
def Prog.inputs (who : Cfg X Y M C n T → Prop) : ℝ := 𝔼 H, P.nodes fun c o => match o with
  | .round inp => if who c then ∑ w, if Fits inp w then wid (inp w.2.1) * ‖c.ψ H H' w‖ ^ 2 else 0 else 0
  | _ => 0
/-- r numbers the rounds at the nodes that satisfy who, and there are at most D of them on each branch. -/
def Prog.Numbers (who : Cfg X Y M C n T → Prop) (r : Cfg X Y M C n T → ℕ) (D : ℕ) : Prop :=
  P.All (fun c o => (∀ e, r c ≤ r (c.next o e)) ∧ (o.IsRound → who c → r c < D ∧ ∀ e, r c < r (c.next o e))) .start

end OracleKit
