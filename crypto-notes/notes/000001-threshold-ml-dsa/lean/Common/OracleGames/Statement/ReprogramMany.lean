import Common.OracleGames.Statement.Rules
import Common.Prog
import Common.Oracle
/-! # The game ReprogramMany: lists of points that are drawn and set anew

A call of set names a distribution on lists of points with side data. In world true each drawn point forgets its value.
Reprogram is the case of one point a call. -/
noncomputable section
namespace Common.ReprogramMany
open Classical Function
open scoped ENNReal
variable {Q X S Y α : Type} {R : Q → Type}
inductive Call (X S : Type) | ask (x : X) | set (p : PMF (List X × S))
abbrev Call.Reply (Y : Type) : Call X S → Type | .ask _ => Y | .set _ => List X × S
abbrev Player (X S Y α : Type) := Prog (Call X S) (Call.Reply Y) α
variable [Fintype Y] [Nonempty Y]
def law (new : Bool) : Player X S Y α → (X → Option Y) → PMF α
  | .ret a, _ => .pure a
  | .draw p k, T => p.bind fun b => law new (k b) T
  | .ask (.ask x) k, T => match T x with
    | some y => law new (k y) T
    | none => (unif Y).bind fun y => law new (k y) (update T x (some y))
  | .ask (.set p) k, T => p.bind fun z => law new (k z) fun x => if new ∧ x ∈ z.1 then none else T x
def chance (new : Bool) (D : Player X S Y Bool) : ℝ := (law new D (fun _ => none) true).toReal
/-- On each path D calls set at most m times, each time on a law under which no point is drawn with a chance above ε. -/
def Sets (ε : ℝ≥0∞) : Player X S Y α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, m => ∀ b ∈ p.support, Sets ε (k b) m
  | .ask (.ask _) k, m => ∀ y, Sets ε (k y) m
  | .ask (.set p) k, m => 0 < m ∧ (∀ x, (p.map fun z => x ∈ z.1) True ≤ ε) ∧ ∀ z ∈ p.support, Sets ε (k z) (m - 1)
/-- The worlds are near both ways for each relay that answers calls by ask. -/
def Resists (o : Q → Bool) (p : Prog Q R Bool) (k n m : ℕ) (ε x e : ℝ) : Prop := ∀ (X S Y : Type) [Fintype Y] [Nonempty Y]
  (W : Relay R (Call.Reply (X := X) (S := S) Y)), W.Fits o (· matches .ask _) (· matches .ask _) p k n →
  Sets (.ofReal ε) (W.run p) m →
  Near (chance false (W.run p)) (chance true (W.run p)) x e ∧ Near (chance true (W.run p)) (chance false (W.run p)) x e
/-- The rule for a program with at most q calls of oracles. -/
def Counted : Prop := ∀ (Q : Type) (R : Q → Type) o (p : Prog Q R Bool) (q k n m : ℕ) (ε : ℝ), 0 ≤ ε → Law.Calls o p q →
  Resists o p k n m ε 0 ((k * q + n) * m * ε)
end Common.ReprogramMany
