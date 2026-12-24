import Glaze.Game.Quantum.At228.Quantum.Statement.ShortAnswers
import Glaze.Game.Quantum.At228.Quantum.Proof.Wire.ShortHosts
import Glaze.Game.Quantum.At228.Quantum.Proof.Wire.Lifted
import Glaze.Game.Quantum.At228.Quantum.Proof.Whole.Limits
import Glaze.Game.Quantum.At228.Quantum.Proof.Whole.Seeds
import Glaze.Game.Quantum.At228.Quantum.Proof.Whole.Sampled
import Glaze.Game.Quantum.Proof.Wire.ShortTop
/-! # The solvers at the end, with short answers for commitments -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (setup)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Mine₂ Networked)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Mine₂
export Glaze.Game.Quantum.Mine₂ (Ans)
end Glaze.Game.At228.Quantum.Mine₂
namespace Glaze.Game.At228.Quantum.Pool.Clerked
end Glaze.Game.At228.Quantum.Pool.Clerked
namespace Glaze.Game.At228.Quantum.Sessions.Paid
end Glaze.Game.At228.Quantum.Sessions.Paid
namespace Glaze.Game.At228.Quantum.Tossing
export Glaze.Game.Quantum.Tossing (AllCounts Source bundles points)
end Glaze.Game.At228.Quantum.Tossing
namespace Glaze.Game.At228.Quantum.Tossing.Raising
export Glaze.Game.Quantum.Tossing.Raising (raised_counts)
end Glaze.Game.At228.Quantum.Tossing.Raising
namespace Glaze.Game.At228.Quantum.Tossing.Short
export Glaze.Game.Quantum.Tossing.Short (Trades both_laws calling_bundles calling_points counts_back lane long_routed raisedFree routed same_routed short_routed single_bundles trades_lane wider)
end Glaze.Game.At228.Quantum.Tossing.Short
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.At228.Quantum.Tossing.Short
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Classical Function JointTest _root_.Quantum OnEngine Raising
open MoulinUnaided.EngineWire (Suite wire)
open Sess (Costs row_sizes)
open Sessions.Paid Pool.Clerked

variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)} {Z Y : Type} {V : Z → Type} {U : Y → Type} (r : ℕ)

variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} (𝒜 : Networked (All.model D oneKey k n Qr) Φ V) (ν : (z : Z) → PMF (V z))
/-- The adversary with an ideal dealer and exact draws on the free source, and the route below both databases. -/
def strippedFree := recast (unseeded C (raisedFree r 𝒜 ν))
def road (σ : Source Φ.plan U) := wider (wider (wider (lane (M := All.model D oneKey k n Qr) (V := V) r σ) (Ora₄.Ans (ρ := Γ.ρ))) (Apart.Ans (Γ := Γ))) (Mine₂.Ans (Γ := Γ))
theorem stripped_short : strippedShort r 𝒜 ν = routed (wider (lane r (points Φ.plan)) _) (strippedFree r 𝒜 ν) := by
  rw [strippedShort, short_routed]; erw [unseeded_routed, recast_routed]; rfl
theorem stripped_long : stripped r 𝒜 ν = routed (wider (lane r (bundles Φ.plan)) _) (strippedFree r 𝒜 ν) := by
  rw [stripped, long_routed]; erw [unseeded_routed, recast_routed]; rfl
theorem stacked_short : stacked n Qr C (strippedShort r 𝒜 ν) = routed (road r (points Φ.plan)) (stacked n Qr C (strippedFree r 𝒜 ν)) :=
  (congrArg (stacked n Qr C) (stripped_short r 𝒜 ν)).trans (stacked_routed C calling_points.wider.own.wider ..)
theorem stacked_long : stacked n Qr C (stripped r 𝒜 ν) = routed (road r (bundles Φ.plan)) (stacked n Qr C (strippedFree r 𝒜 ν)) :=
  (congrArg (stacked n Qr C) (stripped_long r 𝒜 ν)).trans (stacked_routed C calling_bundles.wider.own.wider ..)
theorem trades_road : Trades (stackedLaw (Γ := Γ) (strippedShortLaw (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) (Φ := Φ) r ν)) (road r (points Φ.plan))
    (stackedLaw (Γ := Γ) (strippedLaw (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) (Φ := Φ) r ν)) (road r (bundles Φ.plan)) := by
  simp only [stackedLaw, strippedShortLaw, strippedLaw, both_laws]
  exact (((trades_lane r ν).right _).right _).right _
theorem plays_same (x) : Same ((stacked n Qr C (strippedShort r 𝒜 ν)).plays (stackedLaw (strippedShortLaw (Φ := Φ) r ν)) x)
    ((stacked n Qr C (stripped r 𝒜 ν)).plays (stackedLaw (strippedLaw (Φ := Φ) r ν)) x) := by
  have := same_routed (trades_road (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) (Φ := Φ) r ν) (stacked n Qr C (strippedFree r 𝒜 ν)) x
  rw [stacked_short, stacked_long]
  exact this
theorem free_counts {q d h l : ℕ} (u : AllCounts 𝒜 q d h l) : (strippedFree r 𝒜 ν).Counts q d (h + 520 * l) (2 * l) :=
  counts_back single_bundles.wider.own.wider (stripped_long r 𝒜 ν ▸ Quantum.Whole.counts_recast (Quantum.Whole.Unseed.counts (raised_counts ν u)))
end Glaze.Game.At228.Quantum.Tossing.Short
