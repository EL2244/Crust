import Glaze.Game.Quantum.At228.Quantum.Statement.Whole
import Glaze.Game.Quantum.Proof.Sessions.Top
import Glaze.Game.Quantum.At228.Statement.Whole
import Glaze.Game.Quantum.At228.Proof.Whole
import Common.OracleGames.Proof.Chains
import Glaze.Game.Quantum.Proof.Whole.Join
/-! # The three layers give unforgeability over ideal coins -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Reaches Realizes ToKeyOnly ToLattices both lowGains lowered poolPlain poolRoot)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Whole
export Glaze.Game.Quantum.Whole (bound_nonneg terms_nonneg)
end Glaze.Game.At228.Quantum.Whole
noncomputable section
namespace Glaze.Game.At228.Quantum.Whole
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum Real
open Finset hiding image
variable {Γ : Setting} {n : Numbers}

instance (z : Apart Γ) : Countable (Apart.Ans z) := by
  rcases z with z | z
  · cases z <;> infer_instance
  · infer_instance

theorem unforgeable_of (h₃ : Argues) (h₂ : Realizes) (h₁ : ToKeyOnly) (h₀ : ToLattices) : Unforgeable := by
  intro Γ n Qr C U j Z V _ ν 𝒜 q d h M fit tame sub cnt B
  obtain ⟨a₃, c₃⟩ := h₃ Γ C n Qr Z V ν 𝒜 q d h M fit.row tame cnt
  obtain ⟨a₂, g⟩ := h₂ Γ C n Qr _ _ (both ν Apart.law) _ q d _ _ fit.row (Hybrid.few_of fit.row sub) c₃
  rw [show 2 * (2 ^ 5 * M) = 2 ^ 6 * M by omega] at g
  have fit' : Γ.Fits (lowered n M) := ⟨fit.row, fit.dealer, fit.chances, fit.covers, fit.order⟩
  obtain ⟨-, join, more, last⟩ := chains
  obtain ⟨r₁, p₁⟩ := terms_nonneg (n := lowered n M) g.1 Γ.ρ.m
  have loss : 0 ≤ poolLoss { n with q := 2 ^ 25 * (2 ^ 5 * M + 1), qM := 2 ^ 5 * M } Qr Γ.ρ.N := by unfold poolLoss; positivity
  have p₂ : 0 ≤ poolPlain q (h + 2 ^ 21 * M) (2 ^ 5 * M) Γ.ρ.N Qr := by unfold poolPlain; positivity
  have r₂ : 0 ≤ poolRoot q d (h + 2 ^ 21 * M) (2 ^ 5 * M) Γ.ρ.N Qr := by unfold poolRoot; positivity
  have p₃ : 0 ≤ proofPlain q d h (2 ^ 5 * M) (Γ.ρ.N * n.Qa) := by unfold proofPlain roundLoss; positivity
  have all {x : ℝ} (hx : 0 ≤ x) (a₁ : Reaches (lowered n M) C (realize C n.Qa n.Qs Qr ((stacked n Qr C 𝒜).plays (stackedLaw ν)))
      (lowGains q d h M) x) : advantage₃ C n Qr (𝒜.plays ν) ≤ wholeBound n Qr q d h M Γ.ρ.N Γ.ρ.m x := by
    have b₂ := join _ _ _ _ _ _ _ (Env.pr_nonneg ..) (add_nonneg (bound_nonneg fit' _ _ hx) p₁) (add_nonneg loss p₂) r₁
      (more _ _ _ _ _ _ _ (add_assoc ..).le le_rfl a₂) a₁
    have b₃ := join _ _ _ _ _ _ _ (Env.pr_nonneg ..) (add_nonneg (bound_nonneg fit' _ _ hx) (by positivity)) p₃ (add_nonneg r₂ r₁) a₃ b₂
    refine last _ _ _ _ (Env.pr_nonneg ..) (more _ _ _ _ _ _ _ (le_of_eq ?_) (le_of_eq ?_) b₃)
    · unfold wholePlain lowGains; ring
    · unfold wholeRoot lowGains; ring
  exact ⟨all (keyOnly_nonneg ..) (h₁ Γ _ C U j _ _ fit' sub g),
    all ((keyOnly_nonneg ..).trans (keyOnly_le_hardness fit U _)) (h₀ Γ _ C U j _ _ fit' sub g)⟩

end Glaze.Game.At228.Quantum.Whole
