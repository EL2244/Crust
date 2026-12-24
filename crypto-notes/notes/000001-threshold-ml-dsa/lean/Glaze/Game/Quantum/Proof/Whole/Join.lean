import Glaze.Game.Quantum.Statement.Whole
import Glaze.Game.Quantum.Proof.Sessions.Top
import Common.OracleGames.Proof.Chains
/-! # The three layers give unforgeability over ideal coins -/
noncomputable section
namespace Glaze.Game.Quantum.Whole
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum Real
open Finset hiding image
variable {Γ : Setting} {n : Numbers}

theorem reading : Reading := fun p r x e _ h hx => by
  rw [Near, sqrt_le_iff, add_sq, sq_sqrt h]
  exact ⟨fun u => by linarith [u.2], fun u => ⟨by positivity, by linarith⟩⟩

instance (z : Apart Γ) : Countable (Apart.Ans z) := by
  rcases z with z | z
  · cases z <;> infer_instance
  · infer_instance
instance {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} [∀ z, Countable (V z)] [∀ z, Countable (V' z)] (z : Z ⊕ Z') : Countable (Two V V' z) := by
  cases z <;> infer_instance
theorem bound_nonneg (fit : Γ.Fits n) (v : Gains) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ bound n v m x := by
  have es : 0 ≤ Numbers.es := by norm_num [Numbers.es, smoothFactor]
  obtain ⟨hZ, ht, hf, hl⟩ := fit.chances.ranges
  replace hZ := zero_le_one.trans hZ
  have hR : 0 ≤ n.R := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos (ENNReal.toReal_nonneg (a := (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d})) (not_le.1 c).le
    linarith [fit.dealer.rate]
  have hL : 0 ≤ loopFactor (n.figures m) n.L := div_nonneg (pow_nonneg es _) (sub_nonneg.2 (exp_le_one_iff.2 (by
    rw [neg_div]; exact neg_nonpos.2 (by positivity))))
  have hs := fit.covers.1
  have hc : 0 ≤ JointTest.Quantum.clash (atCore n v) n.counts n.moves := add_nonneg (le_max_right ..) (by positivity)
  have hn : 0 ≤ JointTest.Quantum.fresh (atCore n v) (n.figures m) n.counts n.moves :=
    add_nonneg (add_nonneg (le_max_right ..) (by positivity)) (by positivity)
  simp only [bound]
  positivity
theorem terms_nonneg {v : Gains} (g : Signed v) (m : ℕ) : 0 ≤ rootTerm n v m ∧ 0 ≤ plainTerm n v m := by
  obtain ⟨a, b, -⟩ := g 1 (own n) 0 (m.choose 2 / 2 ^ 256) (by positivity)
  obtain ⟨c, d, -⟩ := g 1 (own n) 0 (1 / 2 ^ 256) (by positivity)
  obtain ⟨-, -, -, e, -, -, f⟩ := g 1 (own n) (2 ^ 512) (1 / 2 ^ 512) (by positivity)
  unfold rootTerm plainTerm
  exact ⟨by positivity, by positivity⟩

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

end Glaze.Game.Quantum.Whole
