import Glaze.Game.Quantum.Proof.OnNetwork.Lifted
import Glaze.Game.Quantum.Proof.Joined.Secure
import Glaze.Game.Quantum.Proof.Joined.Sizes
/-! # The join on the engine's network: the bound in the whole game and in numbers -/
noncomputable section
namespace Glaze.Game.Quantum.Netting
open Common hiding Vec
open Common.Threshold Classical JointTest _root_.Quantum OnEngine Joining

section
variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R r : ℕ} {Z : Type} {V : Z → Type} [c : ∀ z, Countable (V z)]
  (ν : (z : Z) → PMF (V z))
theorem countable_lifted (z) : Countable (((holding' ν).comp (netLayer C R M r)).V z) := by
  rcases z with z | z | z
  exacts [c z, z.elim, z.elim]
theorem countable_bared (z) : Countable (Two ((holding' ν).comp (netLayer C R M r)).V (Ora₄.Ans (ρ := Γ.ρ)) z) := by
  rcases z with z | z
  exacts [countable_lifted ν z, countable_deal z]
end
theorem advantage_nonneg {Γ : Setting} (C n Qr B) : 0 ≤ advantage₃ (Γ := Γ) C n Qr B := ENNReal.toReal_nonneg
attribute [local irreducible] OnEngine.total OnEngine.forgery OnEngine.advantage Draws.advantage Netted.lifted Netted.liftedLaw unseeded recast wholeForger
  wholeBound Quantal.Counts in
theorem secure_of (hC : NetToCoins) (hU : Unforgeable) (hS : Seeds) (hD : Sampled) : NetSecure := by
  intro Γ P oneKey k C R n Qr r U j Z V cV ν 𝒜 q d h l sub u e fit tame e0 e1 meets A B
  have few := Hybrid.few_of fit.row sub
  have := countable_lifted (M := All.model P.draws oneKey k n Qr) (C := C) (R := R) (r := r) ν
  have := countable_bared (M := All.model P.draws oneKey k n Qr) (C := C) (R := R) (r := r) ν
  have t := hC Γ _ C R _ r Z V ν 𝒜 q d h _ u fit.row few
  have s := hS Γ P.draws oneKey k C n Qr _ _ (𝒜.liftedLaw r ν) (𝒜.lifted r ν) q d h _ fit.row fit.dealer few (lifted_counts ν u)
  have a := hD Γ P e C n Qr _ _ (𝒜.baredLaw r ν) _ q d h _ fit.row fit.dealer e0 e1 meets s.2
  have w := hU Γ n Qr C U j _ _ (𝒜.baredLaw r ν) _ q d h _ fit tame sub a.2
  have top {x : ℝ} (le : advantage₃ C n Qr ((𝒜.bared r ν).plays (𝒜.baredLaw r ν)) ≤ wholeBound n Qr q d h (2 * l) Γ.ρ.N Γ.ρ.m x) :
      OnEngine.forgery r A ≤ OnEngine.total r A (joinedBound Γ C n Qr k e q d h l x) := by
    refine t.trans (OnEngine.total_mono (le_of_near s.1 (by unfold OnEngine.advantage; exact ENNReal.toReal_nonneg) (a.1.trans ?_)))
    have z : 0 ≤ advantage₃ C n Qr ((𝒜.bared r ν).plays (𝒜.baredLaw r ν)) := advantage_nonneg ..
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow z le (by norm_num)) (Real.exp_pos _).le) _
  exact ⟨top w.1, top w.2, a.2⟩
attribute [local irreducible] OnEngine.total OnEngine.forgery joinedBound hardnessBy hardness JointTest.keyOnly wholeCircuit wholeForger in
theorem assembled_of (hS : NetSecure) (hN : WholeNamed) : NetAssembled := by
  intro Γ P oneKey k C R n Qr r U j Z V cV ν 𝒜 q d h l sub u e fit tame e0 e1 meets L run T Bound
  have := countable_bared (M := All.model P.draws oneKey k n Qr) (C := C) (R := R) (r := r) ν
  obtain ⟨s₁, s₂, c⟩ := hS Γ P oneKey k C R n Qr r U j Z V ν 𝒜 q d h l sub u e fit tame e0 e1 meets
  obtain ⟨n₁, n₂, -⟩ := hN Γ n Qr C U j _ _ (𝒜.baredLaw r ν) (𝒜.bared r ν) q d h _ fit tame sub c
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
attribute [local irreducible] OnEngine.total OnEngine.forgery wholeForger hardness joinedBound in
theorem inFigures_of (h : NetSecure) : NetInFigures := by
  intro Γ P oneKey k C R n Qr r U j Z V _ ν 𝒜 q d h' l sub c hk meets z
  subst hk
  obtain ⟨fit, tame⟩ := fits_of_specified z.specified.1
  have s := (h Γ P oneKey 256 C R n Qr r U j Z V ν 𝒜 q d h' l sub c _ fit tame (pow_nonneg (by norm_num) _) (by norm_num) meets).2.1
  have f := sizes Γ _ C R _ (𝒜.plays ν) n Qr r q d h' l _ z ((keyOnly_nonneg ..).trans
    (keyOnly_le_hardness fit U (wholeForger n Qr C U j (𝒜.baredLaw r ν) (𝒜.bared r ν) (2 * l))))
  exact ⟨fun c => s.trans (f.1 c), fun c => s.trans (f.2.1 c), fun c => s.trans (f.2.2 c)⟩
end Glaze.Game.Quantum.Netting
