import Glaze.Game.Quantum.Proof.Joined.Lifted
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Plan
import Glaze.Game.Quantum.At228.Proof.Engine.WireTop
import Glaze.Game.Proof.Pool.Top
import Glaze.Game.Quantum.Proof.Joined.Secure
/-! # The join with the engine: the bound in the whole game -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (ToCoins)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Networked Quantal ToCoins hardnessBy liftedLaw)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Joining
export Glaze.Game.Quantum.Joining (countable_bared countable_lifted le_of_near lifted_counts wirePlayed)
end Glaze.Game.At228.Quantum.Joining
namespace Glaze.Game.At228.Quantum.Networked
export Glaze.Game.Quantum.Networked (lifted)
end Glaze.Game.At228.Quantum.Networked
namespace Glaze.Game.At228.Quantum.Quantal
export Glaze.Game.Quantum.Quantal (Counts)
end Glaze.Game.At228.Quantum.Quantal
noncomputable section
namespace Glaze.Game.At228.Quantum.Joining
open Common hiding Vec
open Common.Threshold Classical _root_.Quantum OnEngine

theorem redrawn_mono {N : ℕ} {ε d x y : ℝ} (z : 0 ≤ x) (le : x ≤ y) : redrawn N ε 16384 d x ≤ redrawn N ε 16384 d y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow z le (by norm_num)) (Real.exp_pos _).le) _
attribute [local irreducible] OnEngine.advantage Draws.advantage unseeded recast wholeForger wholeBound Quantal.Counts in
/-- The bound over ideal coins, for each adversary within the counts. -/
theorem ideal_of (hU : Unforgeable) (hS : Seeds) (hD : Sampled) {Γ : Setting} (P : Routine Γ.ρ Γ.R) {oneKey k C} {n : Numbers} (Qr) (U : PieceSet Γ.ρ) (j)
    {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] [∀ z, Countable (Two V (Ora₄.Ans (ρ := Γ.ρ)) z)] (ν : (z : Z) → PMF (V z))
    (𝒜 : Quantal (All.protocol P.draws oneKey k).scheme V) {q d h l e} (sub : C ⊆ U.1) (u : 𝒜.Counts q d h (2 * l)) (fit : Γ.Fits n) (tame : Γ.R.Tame)
    (e0 : 0 ≤ e) (e1 : e ≤ 2⁻¹ ^ 42) (meets : P.Meets e) :
    OnEngine.advantage (All.model P.draws oneKey k n Qr) C (𝒜.plays ν) ≤ joinedBound Γ C n Qr k e q d h l
      (JointTest.keyOnly (shownDeal U) (wholeForger n Qr C U j (both ν Ora₄.law) (recast (unseeded C 𝒜)) (2 * l))) ∧
    OnEngine.advantage (All.model P.draws oneKey k n Qr) C (𝒜.plays ν) ≤ joinedBound Γ C n Qr k e q d h l
      (hardness U (wholeForger n Qr C U j (both ν Ora₄.law) (recast (unseeded C 𝒜)) (2 * l))) ∧
    (recast (unseeded C 𝒜)).Counts q d h (2 * l) := by
  have s := hS Γ P.draws oneKey k C n Qr _ _ ν 𝒜 q d h _ fit.row fit.dealer (Hybrid.few_of fit.row sub) u
  have a := hD Γ P e C n Qr _ _ (both ν Ora₄.law) _ q d h _ fit.row fit.dealer e0 e1 meets s.2
  have w := hU Γ n Qr C U j _ _ (both ν Ora₄.law) _ q d h _ fit tame sub a.2
  have top {x : ℝ} (le : advantage₃ C n Qr ((recast (unseeded C 𝒜)).plays (both ν Ora₄.law)) ≤ wholeBound n Qr q d h (2 * l) Γ.ρ.N Γ.ρ.m x) :
      OnEngine.advantage (All.model P.draws oneKey k n Qr) C (𝒜.plays ν) ≤ joinedBound Γ C n Qr k e q d h l x := by
    rw [joinedBound]
    exact le_of_near s.1 (by unfold OnEngine.advantage; exact ENNReal.toReal_nonneg) (a.1.trans (redrawn_mono ENNReal.toReal_nonneg le))
  exact ⟨top w.1, top w.2, a.2⟩
attribute [local irreducible] OnWire.total OnWire.forgery OnEngine.advantage Draws.advantage Networked.lifted liftedLaw unseeded recast wholeForger
  wholeBound Quantal.Counts in
theorem secure_of (hC : ToCoins) (hU : Unforgeable) (hS : Seeds) (hD : Sampled) : Secure := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V cV ν 𝒜 q d h l m g sub u b e fit tame e0 e1 meets
  have := countable_lifted (M := All.model P.draws oneKey k n Qr) (Φ := Φ) (r := r) ν
  have := countable_bared (M := All.model P.draws oneKey k n Qr) (Φ := Φ) (r := r) ν
  have t := hC Γ _ _ C R Φ r Z V ν 𝒜 q d h l u m g fit.row (Hybrid.few_of fit.row sub) b
  have i := ideal_of hU hS hD P Qr U j (liftedLaw ν r) (𝒜.lifted ν r) sub (lifted_counts ν u) fit tame e0 e1 meets
  rw [Networked.bared, baredLaw]
  exact ⟨t.trans (OnWire.total_mono i.1), t.trans (OnWire.total_mono i.2.1), i.2.2⟩
attribute [local irreducible] OnWire.total OnWire.forgery joinedBound hardnessBy hardness JointTest.keyOnly wholeCircuit wholeForger in
theorem assembled_of (hS : Secure) (hN : WholeNamed) : JoinedAssembled := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V cV ν 𝒜 q d h l m g sub u b e fit tame e0 e1 meets L run T Bound
  have := countable_bared (M := All.model P.draws oneKey k n Qr) (Φ := Φ) (r := r) ν
  obtain ⟨s₁, s₂, c⟩ := hS Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m g sub u b e fit tame e0 e1 meets
  obtain ⟨n₁, n₂, -⟩ := hN Γ n Qr C U j _ _ (baredLaw (Φ := Φ) r ν) (Networked.bared r 𝒜 ν) q d h _ fit tame sub c
  have w := (wirePlayed Γ _ _ C R Φ r Z V ν 𝒜 q d h l u).2.2.2 T
  exact ⟨w.symm.trans_le (n₁ ▸ s₁), w.symm.trans_le (n₂ ▸ s₂)⟩
end Glaze.Game.At228.Quantum.Joining
