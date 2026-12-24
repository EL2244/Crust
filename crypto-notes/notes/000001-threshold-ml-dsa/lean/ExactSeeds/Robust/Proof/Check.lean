import ExactSeeds.Robust.Proof.Sums
import ExactSeeds.Robust.Proof.CheckLuck
/-! A test is sound off lucky coins, and complete. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
open SeedEngine (Meets)
open scoped ENNReal
set_option linter.unusedVariables false
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {x x' : X.G.Test} {r : Request X.Γ}
variable {V : X.Vals}

theorem fair_sound (h : V.Fair u) (q : u.check X.t = some x) (n : ∀ i, V.tested x u.last c i = 0) : V.True x c :=
  Checks.sound h q n
theorem true_tested (h : X.Grown u) (q : u.check X.t = some x) (w : V.True x c) (i) : V.tested x u.last c i = 0 :=
  Checks.complete (Checks.check_shaped q) w _ i
theorem _root_.ExactSeeds.Robust.Proof.luckRare : LuckRare := Checks.rare
end ExactSeeds.Robust.Proof.Setup
