import Glaze.Game.Quantum.Proof.Joined.Lifted
import Glaze.Game.Proof.Pool.Top
/-! # The join with the engine: the bound in the whole game -/
noncomputable section
namespace Glaze.Game.Quantum.Joining
open Common hiding Vec
open Common.Threshold Classical _root_.Quantum OnEngine

theorem le_of_near {p r r' x e : ℝ} (h : Near p r x e) (p0 : 0 ≤ p) (le : r ≤ r') : p ≤ (√(r' + e) + x) ^ 2 :=
  (Real.sq_sqrt p0).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.trans (by gcongr)) 2)
theorem advantage₃_nonneg {Γ : Setting} (C n Qr B) : 0 ≤ advantage₃ (Γ := Γ) C n Qr B := ENNReal.toReal_nonneg
theorem countable_deal {ρ : Row} (z : Ora₄ ρ) : Countable z.Ans := by
  have : Countable (Deal ρ) := Function.Injective.countable (f := fun d => (d.piece, d.estimate)) fun ⟨_, _⟩ ⟨_, _⟩ e => by cases e; rfl
  cases z <;> infer_instance
section
variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R r : ℕ} {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)} {Z : Type}
  {V : Z → Type} [c : ∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z))
theorem countable_lifted (z) : Countable (((holding' ν).comp (overCoins M Φ r)).V z) := by
  rcases z with z | z | z | z
  exacts [c z, z.elim, z.elim, z.elim]
theorem countable_bared (z) : Countable (Two ((holding' ν).comp (overCoins M Φ r)).V (Ora₄.Ans (ρ := Γ.ρ)) z) := by
  rcases z with z | z
  exacts [countable_lifted ν z, countable_deal z]
end
attribute [local irreducible] OnWire.total OnWire.forgery OnEngine.advantage Draws.advantage Networked.lifted liftedLaw unseeded recast wholeForger
  wholeBound Quantal.Counts in
theorem secure_of (hC : ToCoins) (hU : Unforgeable) (hS : Seeds) (hD : Sampled) : Secure := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V cV ν 𝒜 q d h l m g sub u b e fit tame e0 e1 meets A B
  have few := Hybrid.few_of fit.row sub
  have := countable_lifted (M := All.model P.draws oneKey k n Qr) (Φ := Φ) (r := r) ν
  have := countable_bared (M := All.model P.draws oneKey k n Qr) (Φ := Φ) (r := r) ν
  have t := hC Γ _ _ C R Φ r Z V ν 𝒜 q d h l u m g fit.row few b
  have s := hS Γ P.draws oneKey k C n Qr _ _ (liftedLaw ν r) (𝒜.lifted ν r) q d h _ fit.row fit.dealer few (lifted_counts ν u)
  have a := hD Γ P e C n Qr _ _ (baredLaw (Φ := Φ) r ν) _ q d h _ fit.row fit.dealer e0 e1 meets s.2
  have w := hU Γ n Qr C U j _ _ (baredLaw (Φ := Φ) r ν) _ q d h _ fit tame sub a.2
  have top {x : ℝ} (le : advantage₃ C n Qr ((𝒜.bared r ν).plays (baredLaw (Φ := Φ) r ν)) ≤ wholeBound n Qr q d h (2 * l) Γ.ρ.N Γ.ρ.m x) :
      OnWire.forgery r A ≤ OnWire.total r A m g (joinedBound Γ C n Qr k e q d h l x) := by
    refine t.trans (OnWire.total_mono (le_of_near s.1 (by unfold OnEngine.advantage; exact ENNReal.toReal_nonneg) (a.1.trans ?_)))
    have z : 0 ≤ advantage₃ C n Qr ((𝒜.bared r ν).plays (baredLaw (Φ := Φ) r ν)) := advantage₃_nonneg ..
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow z le (by norm_num)) (Real.exp_pos _).le) _
  exact ⟨top w.1, top w.2, a.2⟩
attribute [local irreducible] OnWire.total OnWire.forgery joinedBound hardnessBy hardness JointTest.keyOnly wholeCircuit wholeForger in
theorem assembled_of (hS : Secure) (hN : WholeNamed) : JoinedAssembled := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V cV ν 𝒜 q d h l m g sub u b e fit tame e0 e1 meets L run T Bound
  have := countable_bared (M := All.model P.draws oneKey k n Qr) (Φ := Φ) (r := r) ν
  obtain ⟨s₁, s₂, c⟩ := hS Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m g sub u b e fit tame e0 e1 meets
  obtain ⟨n₁, n₂, -⟩ := hN Γ n Qr C U j _ _ (baredLaw (Φ := Φ) r ν) (𝒜.bared r ν) q d h _ fit tame sub c
  have w := (wirePlayed Γ _ _ C R Φ r Z V ν 𝒜 q d h l u).2.2.2 T
  exact ⟨w.symm.trans_le (n₁ ▸ s₁), w.symm.trans_le (n₂ ▸ s₂)⟩
end Glaze.Game.Quantum.Joining
