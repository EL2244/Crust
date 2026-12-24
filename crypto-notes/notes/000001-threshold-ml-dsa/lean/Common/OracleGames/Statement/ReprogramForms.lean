import Common.OracleGames.Statement.Base
import Common.Prog
import Common.Oracle
/-! # The game Reprogram: the forms that proofs use

Reprogram.law gives a set point a new uniform value. lawForget forgets the point's value instead, so that the next call
draws it anew. lawOn answers from a function drawn whole at the start, and a set puts a new value into that function.
The three give one distribution, the last for a program whose calls and draws stay inside a finite set of points. -/
noncomputable section
namespace Common.Reprogram
open Classical Function
open scoped ENNReal
variable {X S Y α : Type} [Fintype Y] [Nonempty Y]

/-- The game in which set forgets the drawn point's value. -/
def lawForget (new : Bool) : Player X S Y α → (X → Option Y) → PMF α
  | .ret a, _ => .pure a
  | .draw p k, T => p.bind fun b => lawForget new (k b) T
  | .ask (.ask x) k, T => match T x with
    | some y => lawForget new (k y) T
    | none => (unif Y).bind fun y => lawForget new (k y) (update T x (some y))
  | .ask (.set p) k, T => p.bind fun z => lawForget new (k z) (if new then update T z.1 none else T)
/-- The game on an oracle g drawn whole, where set gives the drawn point a new uniform value in g. -/
def lawOn (new : Bool) : Player X S Y α → (X → Y) → PMF α
  | .ret a, _ => .pure a
  | .draw p k, g => p.bind fun b => lawOn new (k b) g
  | .ask (.ask x) k, g => lawOn new (k (g x)) g
  | .ask (.set p) k, g => p.bind fun z => (unif Y).bind fun y => lawOn new (k z) (if new then update g z.1 y else g)
/-- Each call and each law of set stays inside s. -/
def Inside (s : Finset X) : Player X S Y α → Prop
  | .ret _ => True
  | .draw p k => ∀ b ∈ p.support, Inside s (k b)
  | .ask (.ask x) k => x ∈ s ∧ ∀ y, Inside s (k y)
  | .ask (.set p) k => ∀ z ∈ p.support, z.1 ∈ s ∧ Inside s (k z)
/-- A function on s, with the value y0 elsewhere. -/
def extend (s : Finset X) (y0 : Y) (f : s → Y) : X → Y := fun x => if h : x ∈ s then f ⟨x, h⟩ else y0

/-- The mean, in the world where set changes nothing, of the sum over the calls of set of the largest mass of a point. -/
def masses : Player X S Y α → (X → Option Y) → ℝ≥0∞
  | .ret _, _ => 0
  | .draw p k, T => ∑' b, p b * masses (k b) T
  | .ask (.ask x) k, T => match T x with
    | some y => masses (k y) T
    | none => ∑' y, unif Y y * masses (k y) (update T x (some y))
  | .ask (.set p) k, T => (⨆ x, p.map Prod.fst x) + ∑' z, p z * masses (k z) T
/-- The bound with masses in the mean, for a program that calls the oracle at most n times. -/
def CountedMean : Prop := ∀ (X S Y : Type) [Fintype Y] [Nonempty Y] (D : Player X S Y Bool) (n : ℕ),
  Law.Calls (· matches .ask _) D n → ENNReal.ofReal (gap D) ≤ n * masses D fun _ => none
/-- A bound on each law bounds the mean. -/
def MassesLe : Prop := ∀ (X S Y α : Type) [Fintype Y] [Nonempty Y] (D : Player X S Y α) (ε : ℝ≥0∞) (m : ℕ) T,
  Sets ε D m → masses D T ≤ m * ε
/-- Forgetting and a new value give one law. -/
def Forgets : Prop := ∀ (X S Y α : Type) [Fintype Y] [Nonempty Y] (D : Player X S Y α) new T,
  law new D T = lawForget new D T
/-- For a program inside s, the oracle may be drawn whole on s at the start. -/
def Whole : Prop := ∀ (X S Y α : Type) [Fintype Y] [Nonempty Y] (s : Finset X) (y0 : Y) (D : Player X S Y α) new,
  Inside s D → law new D (fun _ => none) = (unif (s → Y)).bind fun f => lawOn new D (extend s y0 f)

/-! ## Witness and controls for Counted -/
/-- A player on one bit: it calls the oracle at false, sets false, calls again and says whether the two values agree. -/
def probe : Player Bool Unit Bool Bool := .ask (.ask false) fun y => .ask (.set (PMF.pure (false, ()))) fun _ =>
  .ask (.ask false) fun y' => .ret (y == y')
/-- probe meets the premises with n = 2, m = 1 and ε = 1, and its gap is 1/2. -/
def Witness : Prop := Law.Calls (· matches .ask _) probe 2 ∧ Sets 1 probe 1 ∧ gap probe = 1 / 2
/-- Each premise of Counted is needed: with fewer calls, fewer sets or a smaller ε the bound fails for probe. -/
def Controls : Prop := ¬ Law.Calls (· matches .ask _) probe 0 ∧ ¬ Sets 1 probe 0 ∧ ¬ Sets (.ofReal (1 / 8)) probe 1 ∧
  (0 : ℕ) * 2 * (1 : ℝ) < gap probe ∧ 1 * 0 * (1 : ℝ) < gap probe ∧ 1 * 2 * (1 / 8 : ℝ) < gap probe
end Common.Reprogram
