import Common.OracleGames.Statement.Base
import Common.Prog
import Common.Oracle
/-! # Machines, their shadows, and programs with uniform coins

A machine has a state of any type and a finite list of points of oracles. A step reads the present oracles at those
points as a function and gives a distribution on a new state and a message or an output. Its shadow is the program that,
at each step, calls the oracles at each listed point and then draws from the step's distribution. This is the idea of a
shadow in its plainest form. A machine may read all values, so no useful rule on oracles holds for it, and no claim on quantum
adversaries rests on it: Quantum.Statement.Model defines their shadows directly. Dense says that a program that draws
from any distributions is, under every host, within any ε of a program with uniform coins that keeps its bounds on calls. -/
noncomputable section
namespace Common
open Classical
variable {Q α σ : Type} {R : Q → Type}

/-- points lists the calls of oracles that each step reads, and last is the output of a machine that runs out of steps. -/
structure Machine (Q : Type) (R : Q → Type) (α : Type) where
  (σ : Type) (start : σ) (points : List Q) (steps : ℕ) (last : α)
  (step : σ → ((x : Q) → Option (R x)) → PMF (σ × (Q ⊕ α))) (recv : σ → (x : Q) → R x → σ)
/-- Makes each listed call and returns the answers as a function. -/
def readAll : List Q → Prog Q R ((x : Q) → Option (R x))
  | [] => .ret fun _ => none
  | x :: l => .ask x fun y => (Function.update · x (some y)) <$> readAll l
/-- The shadow, run for n steps from the state s. -/
def Machine.run (M : Machine Q R α) : ℕ → M.σ → Prog Q R α
  | 0, _ => .ret M.last
  | n + 1, s => readAll M.points >>= fun g => .draw (M.step s g) fun
    | (_, .inr a) => .ret a
    | (s', .inl x) => .ask x fun r => M.run n (M.recv s' x r)
def Machine.shadow (M : Machine Q R α) := M.run M.steps M.start
/-- The law of the machine itself beside a host h, where g t holds the present oracles in the host's state t. -/
def Machine.law (M : Machine Q R α) (h : (x : Q) → σ → PMF (R x × σ)) (g : σ → (x : Q) → Option (R x)) :
    ℕ → M.σ → σ → PMF (α × σ)
  | 0, _, t => .pure (M.last, t)
  | n + 1, s, t => (M.step s fun x => if x ∈ M.points then g t x else none).bind fun
    | (_, .inr a) => .pure (a, t)
    | (s', .inl x) => (h x t).bind fun r => M.law h g n (M.recv s' x r.1) r.2

/-- Programs with uniform coins come within any ε of a program that draws from laws, under every host and for every
event, and keep each bound on calls of any kind. -/
def Dense : Prop := ∀ (Q : Type) (R : Q → Type) (α : Type) (p : Prog Q R α) (ε : ℝ), 0 < ε →
  ∃ c : Coin.Prog Q R α, (∀ o n, Law.Calls o p n → c.Calls o n) ∧
    ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) (E : Set (α × σ)),
    |((lawWith h p s).toOuterMeasure E).toReal - ((lawWith h (ofCoins c) s).toOuterMeasure E).toReal| ≤ ε
/-- Beside a host that answers the listed calls from the present oracle and keeps its state, the shadow has the law of
the machine. -/
def Shadows : Prop := ∀ (Q : Type) (R : Q → Type) (α σ : Type) (M : Machine Q R α) (h : (x : Q) → σ → PMF (R x × σ))
  (g : σ → (x : Q) → Option (R x)) t, (∀ x ∈ M.points, ∀ t, ∃ r, g t x = some r ∧ h x t = .pure (r, t)) →
  lawWith h M.shadow t = M.law h g M.steps M.start t
end Common
