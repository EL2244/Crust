import ExactSeeds.SlotRuns.Proof.CheckSound
import ExactSeeds.SlotRuns.Proof.CheckLuck
/-! The check is sound off lucky coins, and complete. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has)
open SeedEngine (Meets)
open scoped ENNReal
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}

variable {V : X.Vals}
theorem fair_sound (h : V.Fair u) (q : u.check X.t = some (k, a)) (n : ∀ i, V.tested u k a c i = 0) : V.True u k a c :=
  Checks.sound h q n
theorem true_tested (h : X.Grown u) (q : u.check X.t = some (k, a)) (w : V.True u k a c) (i) : V.tested u k a c i = 0 :=
  (fun _ _ => Checks.complete w i) h q
theorem _root_.ExactSeeds.SlotRuns.Proof.luckRare : LuckRare := Checks.rare
end ExactSeeds.SlotRuns.Proof.Setup
