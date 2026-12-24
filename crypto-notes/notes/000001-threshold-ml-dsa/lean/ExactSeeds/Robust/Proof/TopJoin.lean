import ExactSeeds.Robust.Proof.Plan
import Common.Tools.StatDist
/-! The four hops give the bound on the distance. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine Setup
open scoped ENNReal
variable {Γ : Profile} (G : Engine Γ)

theorem perCall_nonneg : 0 ≤ G.perCall := by unfold perCall; positivity
theorem bound_nonneg (n : Counts) : 0 ≤ G.bound n := by
  have := perCall_nonneg G
  unfold bound; positivity
theorem least_pos : 0 < G.least := (lt_inf'_iff _).2 fun _ _ => Fintype.card_pos
theorem ofReal_bound (n : Counts) : ENNReal.ofReal (G.bound n) = 3 * (G.all n : ℝ≥0∞) ^ 2 / Fintype.card G.Dg + n.roots / G.least +
    n.calls * .ofReal G.perCall + (tries (Γ := Γ) n : ℕ) / Fintype.card G.Salt := by
  have := perCall_nonneg G
  have d : (0 : ℝ) < Fintype.card G.Dg := by exact_mod_cast Fintype.card_pos
  have m : (0 : ℝ) < Fintype.card G.Salt := by exact_mod_cast Fintype.card_pos
  have k : (0 : ℝ) < G.least := by exact_mod_cast least_pos G
  unfold bound
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos d, ENNReal.ofReal_div_of_pos m,
    ENNReal.ofReal_div_of_pos k, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
theorem squares_le (a b c : ℕ) (d : ℝ≥0∞) :
    3 * (a : ℝ≥0∞) ^ 2 / d + (b : ℝ≥0∞) ^ 2 / d + (c : ℝ≥0∞) ^ 2 / d ≤ 3 * ((a + b + c : ℕ) : ℝ≥0∞) ^ 2 / d := by
  have : 3 * a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 * (a + b + c) ^ 2 := by nlinarith [Nat.zero_le (a * b), Nat.zero_le (a * c), Nat.zero_le (b * c)]
  rw [← ENNReal.add_div, ← ENNReal.add_div]
  exact ENNReal.div_le_div_right (by exact_mod_cast this) d
theorem tallies_bound (n : Counts) : G.tallies.bound ⟨n.leaves, n.tops, n.steps, n.roots, n.lists⟩ =
    n.roots / G.least + (tries (Γ := Γ) n : ℕ) / Fintype.card G.Salt +
      ((tries (Γ := Γ) n + n.steps + (Γ.N + 1) * (n.tops + n.lists) + n.roots : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card G.Dg := by
  simp only [RobustTools.Committing.bound, RobustTools.Committing.all, RobustTools.Committing.tries, tries, Fintype.card_fin]

theorem realizes_of (h₀ : HopAccounts) (h₁ : HopBox) (h₂ : HopMid) (h₃ : HopVault) : Realizes := by
  intro H E Γ G ρ cap a s α B n fits hn W
  let X : Setup := ⟨H, Γ, G, ρ, cap, a, s, fits⟩
  refine (statDist_le_iff (bound_nonneg G n)).2 (excess_le_of_means fun F hF => ?_)
  rw [ofReal_bound G n]
  have one := h₁ X E α B n hn F hF
  rw [tallies_bound G n] at one
  have two := mean_mono (unif G.Streams) fun μ _ => h₂ X E μ α B n hn F hF
  simp only [mean_add, mean_const] at two
  refine ((h₀ X E α B n hn F hF).trans (add_le_add (one.trans (add_le_add (two.trans
    (add_le_add (add_le_add (h₃ X E α B F) le_rfl) le_rfl)) le_rfl)) le_rfl)).trans ?_
  have sq := squares_le ((11 + 2 * G.most) * n.calls + n.offers) (tries (Γ := Γ) n + n.steps + (Γ.N + 1) * (n.tops + n.lists) + n.roots)
    (n.summaries + n.accounts + n.answers) (Fintype.card G.Dg)
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (add_le_add (add_le_add (add_le_add sq le_rfl) le_rfl) le_rfl))
  ring
end ExactSeeds.Robust.Proof
