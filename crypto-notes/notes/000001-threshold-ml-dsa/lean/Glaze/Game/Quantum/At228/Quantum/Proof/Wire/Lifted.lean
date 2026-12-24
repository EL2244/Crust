import Glaze.Game.Quantum.Proof.Wire.LiftedLayers
import Glaze.Game.Quantum.At228.Quantum.Statement.AllOracles
import Glaze.Game.Quantum.At228.Statement.Whole
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Plan
import Glaze.Game.Quantum.At228.Proof.Engine.WireTop
import Glaze.Game.Quantum.Proof.Wire.Countable
import Glaze.Game.Quantum.At228.Statement.EngineWire
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Secure
import Glaze.Game.Quantum.Proof.Wire.Lifted
/-! # All oracles in superposition: the adversary over ideal coins, and the bound in the whole game -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Quantal byBorn hardnessBy)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Joining
export Glaze.Game.Quantum.Joining (le_of_near)
end Glaze.Game.At228.Quantum.Joining
namespace Glaze.Game.At228.Quantum.Quantal
export Glaze.Game.Quantum.Quantal (Counts)
end Glaze.Game.At228.Quantum.Quantal
namespace Glaze.Game.At228.Quantum.Tossing
export Glaze.Game.Quantum.Tossing (AllPlayed AllToCoins allTotal raised raisedLaw)
end Glaze.Game.At228.Quantum.Tossing
namespace Glaze.Game.At228.Quantum.Tossing.Raising
export Glaze.Game.Quantum.Tossing.Raising (countable_raised countable_stripped raised_counts total_mono)
end Glaze.Game.At228.Quantum.Tossing.Raising
noncomputable section
namespace Glaze.Game.At228.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.Hop Function Classical _root_.Quantum _root_.Quantum.Lifting OnEngine Joining Raising
open MoulinUnaided.EngineWire (Suite)
open MoulinUnaided.Joined (via_calls)
open Sess (Costs)

attribute [local irreducible] allTotal OnWire.forgery OnEngine.advantage Draws.advantage raised raisedLaw unseeded recast wholeForger
  wholeBound Quantal.Counts in
theorem allSecure_of (hC : AllToCoins) (hU : Unforgeable) (hS : Seeds) (hD : Sampled) : AllSecure := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V cV ν 𝒜 q d h l m sub u b e fit tame e0 e1 meets
  have := countable_raised (M := All.model P.draws oneKey k n Qr) (Φ := Φ) (r := r) ν
  have := countable_stripped (M := All.model P.draws oneKey k n Qr) (Φ := Φ) (r := r) ν
  have t := hC Γ _ _ C R Φ r Z V ν 𝒜 q d h l u m fit.row (Hybrid.few_of fit.row sub) b
  have i := Joining.ideal_of hU hS hD P Qr U j (raisedLaw r ν) (raised r 𝒜 ν) sub (raised_counts ν u) fit tame e0 e1 meets
  rw [stripped, strippedLaw]
  exact ⟨t.trans (Raising.total_mono i.1), t.trans (Raising.total_mono i.2.1), i.2.2⟩
attribute [local irreducible] allTotal OnWire.forgery joinedBound hardnessBy hardness JointTest.keyOnly wholeCircuit wholeForger byBorn in
theorem allAssembled_of (hS : AllSecure) (hN : WholeNamed) (hP : AllPlayed) : AllAssembled := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V cV ν 𝒜 q d h l m sub u b e fit tame e0 e1 meets L run T Bound
  have := countable_stripped (M := All.model P.draws oneKey k n Qr) (Φ := Φ) (r := r) ν
  obtain ⟨s₁, s₂, c⟩ := hS Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m sub u b e fit tame e0 e1 meets
  obtain ⟨n₁, n₂, -⟩ := hN Γ n Qr C U j _ _ (strippedLaw (Φ := Φ) r ν) (stripped r 𝒜 ν) q d _ _ fit tame sub c
  have w := (hP Γ _ _ C R Φ r Z V ν 𝒜 q d h l u).2.2.2 T
  exact ⟨w.symm.trans_le (n₁ ▸ s₁), w.symm.trans_le (n₂ ▸ s₂)⟩
end Glaze.Game.At228.Quantum.Tossing
