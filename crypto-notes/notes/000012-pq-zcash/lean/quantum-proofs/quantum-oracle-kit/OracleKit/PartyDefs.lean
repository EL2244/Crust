import OracleKit.Runs
/-! Separate budgets, and the price of runs against a classical attacker. Definitions only. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

/-- The number of inputs that the branch e adds to the counter, when the memory holds m. -/
def Op.adds : (o : Op X Y M C n T) → o.Out → M → ℕ
  | round inp, true, m => wid (inp m)
  | _, _, _ => 0

/-- As Paid, where a run costs q, a bound on the probability that a given point lies in one of its layers. -/
inductive PaidList : Prog X Y M C n T → Cfg X Y M C n T → ℝ → Prop
  | stop {c b} : 0 ≤ b → PaidList .stop c b
  | step {o k c b} : (∀ e, PaidList (k e) (c.next o e) (b - o.bound)) → PaidList (.step o k) c b
  | run {E : Type} [Fintype E] (μ : Dist E) (t : E → Lay X Y) (rest : ∀ e, (t e).Path → Prog X Y M C n T)
      (l : ℕ) (q : ℝ) {c b} (q0 : 0 ≤ q) (ok : ∀ e, (t e).Ok l c.cl ∅)
      (mass : ∀ x, (μ.mean fun e => 𝔼 G : X → Y, if ∃ j, x ∈ (t e).nth G j then 1 else 0) ≤ q) :
      (∀ e π, PaidList (rest e π) ((t e).fin (c.next (.draw μ) e) π) (b - q)) →
      PaidList (.step (.draw μ) fun e => (t e).prog (rest e)) c b

namespace Prog
variable [Inhabited M] [Inhabited C] (P : Prog X Y M C n T) (who : Cfg X Y M C n T → Prop)
/-- The mean number of inputs in the rounds at the nodes that satisfy who, under H and H'. -/
def asked (H H' : X → Y) : ℝ := P.nodes fun c o => match o with
  | .round inp => if who c then ∑ w, if Fits inp w then wid (inp w.2.1) * ‖c.ψ H H' w‖ ^ 2 else 0 else 0
  | _ => 0
/-- The part of hits at the nodes that satisfy who. -/
def hitsBy (H H' : X → Y) (S : Finset X) : ℝ := P.nodes fun c o => if who c then wt (o.Hits S) (c.ψ H H') else 0
/-- On the branches that occur, cnt counts the inputs of the rounds at the nodes that fail who. It stays at most l, and the
rest of the counter at most t. -/
def Counts (cnt : Cfg X Y M C n T → ℕ) (t l : ℕ) : Prop := cnt .start = 0 ∧ P.All (fun c o => ∀ e H H' w,
  (c.next o e).ψ H H' w ≠ 0 → (∀ m, cnt (c.next o e) = cnt c + if who c then 0 else o.adds e m) ∧ cnt (c.next o e) ≤ l ∧
  w.1 ≤ cnt (c.next o e) + t) .start
end Prog

end OracleKit
