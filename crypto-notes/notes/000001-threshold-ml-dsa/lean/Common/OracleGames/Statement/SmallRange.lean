import Common.OracleGames.Statement.Probe
import Common.Prog
import Common.Oracle
/-! # The game SmallRange: a second part of each answer that is a function of the first

Each point x has a stem p x, which fixes the type of the second part of its answer. In world false the answers are
uniform pairs. In world true the first part is f x and the second is G (p x, f x), for uniform f and G. The player has
no other access to these tables. The game covers hashing in two steps, as when a challenge is expanded from a digest.
The player sees f x, which it does not in Zhandry's small-range distributions, so the game asks more. -/
noncomputable section
namespace Common.SmallRange
open Classical Function
variable {X P Y : Type} {Z : P → Type} [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)] (p : X → P)

abbrev Player (Y : Type) (Z : P → Type) := Prog (Probe X) (fun c => Y × Z (p c.point)) Bool
/-- The values of f and of G. -/
abbrev Cell (X Y : Type) (Z : P → Type) : X ⊕ P × Y → Type | .inl _ => Y | .inr c => Z c.1
def factored (x : X) : Prog (X ⊕ P × Y) (Cell X Y Z) (Y × Z (p x)) :=
  .ask (.inl x) fun y => .ask (.inr (p x, y)) fun z => .ret (y, z)
def chance : Bool → Player p Y Z → ℝ
  | false, D => (lazy (V := fun x => Y × Z (p x)) (fun _ => unif _)
    (Prod.fst <$> D.serve (fun c _ => (·, ()) <$> call c.point) ()) (fun _ => none) true).toReal
  | true, D => (lazy (V := Cell X Y Z) (fun | .inl _ => unif Y | .inr c => unif (Z c.1))
    (Prod.fst <$> D.serve (fun c _ => (·, ()) <$> factored p c.point) ()) (fun _ => none) true).toReal
/-- The advantage of D. -/
def gap (D : Player p Y Z) : ℝ := |chance p true D - chance p false D|
/-- The bound for a program with at most n calls. -/
def Counted : Prop := ∀ (X P Y : Type) (Z : P → Type) [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)]
  (p : X → P) (D : Player p Y Z) (n : ℕ), Law.Calls (fun _ => true) D n → gap p D ≤ n * (n - 1) / 2 / Fintype.card Y
end Common.SmallRange
