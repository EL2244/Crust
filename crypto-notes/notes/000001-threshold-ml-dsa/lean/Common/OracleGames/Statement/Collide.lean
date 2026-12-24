import Common.OracleGames.Statement.Probe
import Common.Prog
import Common.Oracle
/-! # The game Collide: two classical calls with equal marks

The challenger draws w and hands it to the player. The oracle has a type and a distribution for each point. f gives each
point and value a mark, such as the first 64 bytes of the value. The player wins if two classical calls look at unequal
points get equal marks. Several oracles join on the disjoint union of their domains. -/
noncomputable section
namespace Common.Collide
open Classical Function
variable {W X T : Type} {Y : X → Type}

abbrev Player (W : Type) (Y : X → Type) := W → Prog (Probe X) (fun c => Y c.point) Unit
variable (ω : PMF W) (μ : (x : X) → PMF (Y x)) (f : W → (x : X) → Y x → T)
/-- The value at a point gives the mark of a value at another point with chance at most γ. -/
def Spread (γ : ℝ) : Prop := ∀ w x x' y', x ≠ x' → (μ x).toOuterMeasure {y | f w x y = f w x' y'} ≤ .ofReal γ
/-- The state lists the points of look with their values. -/
def answer (c : Probe X) (l : List ((x : X) × Y x)) : Prog X Y (Y c.point × List ((x : X) × Y x)) :=
  (fun y => (y, if c matches .look _ then ⟨c.point, y⟩ :: l else l)) <$> call c.point
def chance (P : Player W Y) : ℝ :=
  (lazy μ (do
    let w ← sample ω; let r ← (P w).serve answer []
    pure (decide (∃ a ∈ r.2, ∃ b ∈ r.2, a.1 ≠ b.1 ∧ f w a.1 a.2 = f w b.1 b.2))) (fun _ => none) true).toReal
/-- The bound for a program with at most n calls. -/
def Counted : Prop := ∀ (W X T : Type) (Y : X → Type) (ω : PMF W) (μ : (x : X) → PMF (Y x)) (f : W → (x : X) → Y x → T)
  (γ : ℝ) (P : Player W Y) (n : ℕ), 0 ≤ γ → Spread μ f γ → (∀ w, Law.Calls (fun _ => true) (P w) n) →
  chance ω μ f P ≤ n * (n - 1) / 2 * γ
end Common.Collide
