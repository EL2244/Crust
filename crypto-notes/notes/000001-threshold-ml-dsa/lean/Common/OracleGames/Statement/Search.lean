import Common.OracleGames.Statement.Probe
import Common.Prog
import Common.Oracle
/-! # The game Search: a classical call whose value lies in a rare set

The challenger draws w and hands it to the player. The oracle has a type and a distribution for each point. The rare set
of a point is fixed by w and by other oracles, which the player reads at no cost. It reads no message and no value of
the oracle itself. The player wins if some classical call look gets a value in its point's set. -/
noncomputable section
namespace Common.Search
open Classical Function
open scoped ENNReal
variable {W X Z α : Type} {Y : X → Type} {V : Z → Type}
/-- other reads another oracle. ask and look read the oracle, and only a look can win. A query in superposition is answered
by asks. -/
inductive Call (Z X : Type) | other (z : Z) | ask (x : X) | look (x : X)
abbrev Call.Reply (V : Z → Type) (Y : X → Type) : Call Z X → Type | .other z => V z | .ask x | .look x => Y x
abbrev Player (W : Type) (V : Z → Type) (Y : X → Type) := W → Prog (Call Z X) (Call.Reply V Y) Unit
structure Game (W : Type) (V : Z → Type) (Y : X → Type) where
  (ω : PMF W) (ν : (z : Z) → PMF (V z)) (μ : (x : X) → PMF (Y x)) (rare : W → (x : X) → Prog Z V (Set (Y x)))
variable (Γ : Game W V Y)
/-- Under w each rare set has chance at most ε w. -/
def Game.Ok (ε : W → ℝ≥0∞) : Prop :=
  ∀ w x, NoDraw (Γ.rare w x) ∧ Leaves (fun A => (Γ.μ x).toOuterMeasure A ≤ ε w) (Γ.rare w x)
/-- All oracles as one family. -/
abbrev Both (V : Z → Type) (Y : X → Type) : Z ⊕ X → Type | .inl z => V z | .inr x => Y x
def others (p : Prog Z V α) : Prog (Z ⊕ X) (Both V Y) α :=
  Prod.fst <$> p.serve (fun z _ => (·, ()) <$> call (R := Both V Y) (.inl z)) ()
/-- The state lists the points of look with their values. -/
def answer : (c : Call Z X) → List ((x : X) × Y x) → Prog (Z ⊕ X) (Both V Y) (c.Reply V Y × List ((x : X) × Y x))
  | .other z, l => (·, l) <$> call (R := Both V Y) (.inl z)
  | .ask x, l => (·, l) <$> call (R := Both V Y) (.inr x)
  | .look x, l => (fun y => (y, ⟨x, y⟩ :: l)) <$> call (R := Both V Y) (.inr x)
def chance (P : Player W V Y) : ℝ≥0∞ :=
  lazy (V := Both V Y) (fun | .inl z => Γ.ν z | .inr x => Γ.μ x) (do
    let w ← sample Γ.ω; let r ← (P w).serve answer []
    r.2.anyM fun y => (fun A => decide (y.2 ∈ A)) <$> others (Γ.rare w y.1)) (fun _ => none) true
/-- The bound for a program with at most n calls of ask and look. -/
def Counted : Prop := ∀ (W X Z : Type) (Y : X → Type) (V : Z → Type) (Γ : Game W V Y) ε (P : Player W V Y) (n : ℕ),
  Γ.Ok ε → (∀ w, Law.Calls (fun c => !c matches .other _) (P w) n) → chance Γ P ≤ n * ∑' w, Γ.ω w * ε w
end Common.Search
