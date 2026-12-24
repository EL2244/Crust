import Glaze.Game.Quantum.Proof.OnNetwork.Lifted
import Glaze.Game.Quantum.At228.Quantum.Statement.OnNetwork
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Plan
import Glaze.Game.Quantum.At228.Proof.Engine.WireTop
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Secure
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Sizes
import Glaze.Game.Quantum.Proof.OnNetwork.Secure
/-! # The join on the engine's network: the bound in the whole game and in numbers -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (NetToCoins Netted Quantal hardnessBy netAdvantages)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Joining
export Glaze.Game.Quantum.Joining (countable_bared countable_lifted fits_of_specified le_of_near lifted_counts row_le)
end Glaze.Game.At228.Quantum.Joining
namespace Glaze.Game.At228.Quantum.Netted
export Glaze.Game.Quantum.Netted (lifted liftedLaw)
end Glaze.Game.At228.Quantum.Netted
namespace Glaze.Game.At228.Quantum.Netting
export Glaze.Game.Quantum.Netting (countable_bared countable_lifted lifted_counts played)
end Glaze.Game.At228.Quantum.Netting
namespace Glaze.Game.At228.Quantum.Quantal
export Glaze.Game.Quantum.Quantal (Counts)
end Glaze.Game.At228.Quantum.Quantal
noncomputable section
namespace Glaze.Game.At228.Quantum.Netting
open Common hiding Vec
open Common.Threshold Classical JointTest _root_.Quantum OnEngine Joining

attribute [local irreducible] OnEngine.total OnEngine.forgery OnEngine.advantage Draws.advantage Netted.lifted Netted.liftedLaw unseeded recast wholeForger
  wholeBound Quantal.Counts in
theorem secure_of (hC : NetToCoins) (hU : Unforgeable) (hS : Seeds) (hD : Sampled) : NetSecure := by
  intro Γ P oneKey k C R n Qr r U j Z V cV ν 𝒜 q d h l sub u e fit tame e0 e1 meets
  have := countable_lifted (M := All.model P.draws oneKey k n Qr) (C := C) (R := R) (r := r) ν
  have := countable_bared (M := All.model P.draws oneKey k n Qr) (C := C) (R := R) (r := r) ν
  have t := hC Γ _ C R _ r Z V ν 𝒜 q d h _ u fit.row (Hybrid.few_of fit.row sub)
  have i := ideal_of hU hS hD P Qr U j (𝒜.liftedLaw r ν) (𝒜.lifted r ν) sub (lifted_counts ν u) fit tame e0 e1 meets
  rw [Netted.bared, Netted.baredLaw]
  exact ⟨t.trans (OnEngine.total_mono i.1), t.trans (OnEngine.total_mono i.2.1), i.2.2⟩
attribute [local irreducible] OnEngine.total OnEngine.forgery joinedBound hardnessBy hardness JointTest.keyOnly wholeCircuit wholeForger in
theorem assembled_of (hS : NetSecure) (hN : WholeNamed) : NetAssembled := by
  intro Γ P oneKey k C R n Qr r U j Z V cV ν 𝒜 q d h l sub u e fit tame e0 e1 meets L run T Bound
  have := countable_bared (M := All.model P.draws oneKey k n Qr) (C := C) (R := R) (r := r) ν
  obtain ⟨s₁, s₂, c⟩ := hS Γ P oneKey k C R n Qr r U j Z V ν 𝒜 q d h l sub u e fit tame e0 e1 meets
  obtain ⟨n₁, n₂, -⟩ := hN Γ n Qr C U j _ _ (Netted.baredLaw r ν 𝒜) (Netted.bared r ν 𝒜) q d h _ fit tame sub c
  have w := (played.2 Γ _ C R _ r Z V ν 𝒜 q d h _ u).2.2 T
  exact ⟨w.symm.trans_le (n₁ ▸ s₁), w.symm.trans_le (n₂ ▸ s₂)⟩
theorem sizes : NetSizes := by
  intro Γ P C R M A n Qr r q d h l x z hx
  have split (y : ℝ) : OnEngine.total r A y = netAdvantages r A +
      (Γ.ρ.N / 2 ^ 294 + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ))) + Moulin.Engine.factor r * y := by
    unfold OnEngine.total netAdvantages; dsimp only; ring
  have s := OnEngine.small r z.counts.2.1 Γ.ρ.N ((row_le z.specified.1.row).1.trans (by norm_num))
  rw [split]
  exact figures_of (s.2.trans (le_add_of_nonneg_right (by positivity))) (Real.exp_pos _).le s.1 (Real.sqrt_nonneg _)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (add_nonneg proofRoot_nonneg (Real.sqrt_nonneg _)) _)) (joined_le z · hx) (argumentRoot_le z) (joined_scaled z · hx)
    (joined_under z · hx)
attribute [local irreducible] OnEngine.total OnEngine.forgery wholeForger hardness joinedBound in
theorem inFigures_of (h : NetSecure) : NetInFigures := by
  intro Γ P oneKey k C R n Qr r U j Z V _ ν 𝒜 q d h' l sub c hk meets z
  subst hk
  obtain ⟨fit, tame⟩ := fits_of_specified z.specified.1
  have s := (h Γ P oneKey 256 C R n Qr r U j Z V ν 𝒜 q d h' l sub c _ fit tame (pow_nonneg (by norm_num) _) (by norm_num) meets).2.1
  have f := sizes Γ _ C R _ (𝒜.plays ν) n Qr r q d h' l _ z ((keyOnly_nonneg ..).trans
    (keyOnly_le_hardness fit U (wholeForger n Qr C U j (Netted.baredLaw r ν 𝒜) (Netted.bared r ν 𝒜) (2 * l))))
  exact ⟨fun c => s.trans (f.1 c), fun c => s.trans (f.2.1 c), fun c => s.trans (f.2.2.1 c), fun c => s.trans (f.2.2.2 c)⟩
end Glaze.Game.At228.Quantum.Netting
