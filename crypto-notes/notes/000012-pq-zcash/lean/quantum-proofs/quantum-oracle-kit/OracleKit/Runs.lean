import OracleKit.Derived
/-! Atomic runs. Definitions only. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit

/-- The layers of a run, once its randomness is drawn: close a set, or call a point and go on by the answer. -/
inductive Lay (X Y : Type) : Type
  | done
  | shut (Z : Finset X) (k : Lay X Y)
  | call (a : X) (k : Y → Lay X Y)

variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

/-- A step that closes Z and draws nothing. -/
def Op.layer (Z : Finset X) : Op X Y M C n T :=
  .coin Unit ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩ (fun _ => Z) 1 zero_le_one fun x => by
    simp only [Dist.pr, Fintype.sum_unique]; split_ifs <;> simp
/-- A step that draws e and closes nothing. -/
def Op.draw {E : Type} [Fintype E] (μ : Dist E) : Op X Y M C n T :=
  .coin E μ (fun _ => ∅) 0 le_rfl fun x => by simp [Dist.pr]
/-- The bound of a coined Close. -/
def Op.bound : Op X Y M C n T → ℝ | @coin _ _ _ _ _ _ _ _ _ _ _ _ b _ _ => b | _ => 0

namespace Lay
/-- The lists of answers. -/
def Path : Lay X Y → Type
  | done => Unit
  | shut _ k => k.Path
  | call _ k => Σ y, (k y).Path
/-- The run as steps, followed by the rest of the program. -/
def prog : (t : Lay X Y) → (t.Path → Prog X Y M C n T) → Prog X Y M C n T
  | done, rest => rest ()
  | shut Z k, rest => .step (.layer Z) fun _ => k.prog rest
  | call a k, rest => .step (.call a) fun y => (k y).prog fun π => rest ⟨y, π⟩
/-- The node at which the run ends. -/
def fin : (t : Lay X Y) → Cfg X Y M C n T → t.Path → Cfg X Y M C n T
  | done, c, _ => c
  | shut Z k, c, π => k.fin (c.next (.layer Z) ()) π
  | call a k, c, π => (k π.1).fin (c.next (.call a) π.1) π.2
/-- At most l layers, each disjoint from the points U already closed, with calls only in the current layer Z. -/
def Ok : Lay X Y → ℕ → Finset X → Finset X → Prop
  | done, _, _, _ => True
  | shut Z k, l, U, _ => 0 < l ∧ Disjoint Z U ∧ k.Ok (l - 1) (U ∪ Z) Z
  | call a k, l, U, Z => a ∈ Z ∧ ∀ y, (k y).Ok l U Z
/-- The set that layer j closes when G gives the answers. -/
def nth (G : X → Y) : Lay X Y → ℕ → Finset X
  | done, _ => ∅
  | shut Z _, 0 => Z
  | shut _ k, j + 1 => k.nth G j
  | call a k, j => (k (G a)).nth G j
/-- The points that the run closes. -/
def closed : (t : Lay X Y) → t.Path → Finset X
  | done, _ => ∅
  | shut Z k, π => Z ∪ k.closed π
  | call _ k, π => (k π.1).closed π.2
end Lay

/-- P = the sum of √(p i · p j) over i ≤ j < l. -/
def runMass (l : ℕ) (p : ℕ → ℝ) : ℝ := ∑ j ∈ range l, ∑ i ∈ range (j + 1), √(p i * p j)

/-- On each branch below c, the bounds of the coined Closes and the masses P of the runs add up to at most b. -/
inductive Paid : Prog X Y M C n T → Cfg X Y M C n T → ℝ → Prop
  | stop {c b} : Paid .stop c b
  | step {o k c b} : o.bound ≤ b → (∀ e, Paid (k e) (c.next o e) (b - o.bound)) → Paid (.step o k) c b
  | run {E : Type} [Fintype E] (μ : Dist E) (t : E → Lay X Y) (rest : ∀ e, (t e).Path → Prog X Y M C n T)
      (l : ℕ) (p : ℕ → ℝ) {c b} (ok : ∀ e, (t e).Ok l c.cl ∅)
      (mass : ∀ j x, (μ.mean fun e => 𝔼 G : X → Y, if x ∈ (t e).nth G j then 1 else 0) ≤ p j) :
      runMass l p ≤ b → (∀ e π, Paid (rest e π) ((t e).fin (c.next (.draw μ) e) π) (b - runMass l p)) →
      Paid (.step (.draw μ) fun e => (t e).prog (rest e)) c b

/-! The smallest case: a salt s, the value y at (0, s), then the value at (1, y). -/
variable (pt : Bool × Y ↪ X)
/-- The run for the salt s. It ends early where a point is among those already closed. -/
def two (U : Finset X) (s : Y) : Lay X Y :=
  if pt (false, s) ∈ U then .done else .shut {pt (false, s)} <| .call (pt (false, s)) fun y =>
    if pt (true, y) ∈ U then .done else .shut {pt (true, y)} <| .call (pt (true, y)) fun _ => .done

variable (V : ℕ → Finset X → Fin (T + 1) → Matrix (M × (Fin n → Y)) (M × (Fin n → Y)) ℂ) (hV : ∀ i U c, (V i U c)ᴴ * V i U c = 1)
  (inp : ℕ → Finset X → M → Fin n → Option X)
/-- N times: a unitary and a round of the attacker, who knows the closed points U, then a run whose points are released. -/
def many : ℕ → Finset X → Prog X Y M C n T
  | 0, U => .step (.act (V 0 U) (hV 0 U)) fun _ => .stop
  | N + 1, U => .step (.act (V (N + 1) U) (hV _ U)) fun _ => .step (.round (inp N U)) fun _ => .step (.draw (unif Y)) fun s =>
    (two pt U s).prog fun π => .step (.release ((two pt U s).closed π)) fun _ => many N (U ∪ (two pt U s).closed π)

end OracleKit
