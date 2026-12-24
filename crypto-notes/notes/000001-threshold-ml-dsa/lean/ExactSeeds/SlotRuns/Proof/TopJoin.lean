import ExactSeeds.SlotRuns.Proof.Plan
import Common.Tools.StatDist
/-! The three hops give the bound on the distance. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Setup
open scoped ENNReal
variable {Γ : Profile} (G : Engine Γ)

theorem perCall_nonneg : 0 ≤ G.perCall := by unfold perCall; positivity
theorem bound_nonneg (n : Counts) (k : ℕ) : 0 ≤ G.bound n k := by
  have := perCall_nonneg G
  unfold bound; positivity
theorem ofReal_bound (n : Counts) {k : ℕ} (hk : 0 < k) : ENNReal.ofReal (G.bound n k) =
    3 * (G.all n : ℝ≥0∞) ^ 2 / Fintype.card G.Dg + n.tests / k + n.calls * .ofReal G.perCall + n.approvals / Fintype.card G.Mac := by
  have := perCall_nonneg G
  have d : (0 : ℝ) < Fintype.card G.Dg := by exact_mod_cast Fintype.card_pos
  have m : (0 : ℝ) < Fintype.card G.Mac := by exact_mod_cast Fintype.card_pos
  have k' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold bound
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos d, ENNReal.ofReal_div_of_pos m,
    ENNReal.ofReal_div_of_pos k', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

theorem joined (h₁ : HopBox) (h₂ : HopMid) (h₃ : HopVault) : Realizes := by
  intro H E Γ G ρ C cap k a s α B n fits hn W
  let X : Setup := ⟨H, Γ, G, ρ, C, cap, k, a, s, fits⟩
  refine (statDist_le_iff (bound_nonneg G n k)).2 (excess_le_of_means fun F hF => ?_)
  rw [ofReal_bound G n fits.size.1]
  refine (h₁ X E α B n hn F hF).trans ?_
  have two := mean_mono (unif G.Streams) fun μ _ => h₂ X E μ α B n hn F hF
  simp only [mean_add, mean_const] at two
  refine (add_le_add (add_le_add (two.trans (add_le_add (add_le_add (h₃ X E α B F) le_rfl) le_rfl)) le_rfl) le_rfl).trans
    (le_of_eq ?_)
  ring
end ExactSeeds.SlotRuns.Proof
