import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CountsGains
import MoulinHelped.Sealed.OnBytes.Proof.Top
/-! # The gains behind a relay, and the sign of the added term -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority Moulin.Proof
set_option exponentiation.threshold 6000
set_option maxRecDepth 8000
variable {G : Setup} {W : Wire G}

/-- The gains behind a relay with three private calls for each call and m calls of its own. -/
abbrev relayed (n d k m : ℕ) : Gains := (Gains.quantum n d k).under (· + 3) m
theorem mono_relayed (n d k m : ℕ) : Mono (relayed n d k m) := by
  refine ⟨fun c c' μ μ' l a b => ?_, fun c c' j μ l a => ?_, fun c c' μ l a => ?_⟩ <;> simp only [relayed, Gains.under, Gains.quantum] <;>
    have l' : (c : ℝ) ≤ c' := Nat.cast_le.2 l
  · exact ⟨by gcongr, by push_cast; gcongr, by positivity, by positivity⟩
  · exact ⟨by push_cast; gcongr, by push_cast; gcongr, by positivity, by positivity⟩
  · push_cast; gcongr
theorem collide_relayed (n d k m c : ℕ) {μ : ℝ} (h : 0 ≤ μ) : 0 ≤ (relayed n d k m).collide 1 c μ := by
  simp only [relayed, Gains.under, Gains.quantum]; positivity
theorem search_relayed (n d k m : ℕ) {c c' : ℕ} {μ : ℝ} (h : 0 ≤ μ) (l : c ≤ c') :
    max 0 ((relayed n d k m).search 1 c μ) ≤ (relayed n d k m).search 1 c' μ := by
  have : (c : ℝ) ≤ c' := Nat.cast_le.2 l
  simp only [relayed, Gains.under, Gains.quantum]
  refine max_le (sq_nonneg _) ?_
  push_cast; gcongr
theorem added_nonneg (G : Setup) (n c M : ℕ) : 0 ≤ addedTerm (.counted n) G c M := by
  have a₁ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ secrets G M / 2 ^ 512 by positivity) le_rfl).2.2.2
  have a₂ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 384 by positivity) le_rfl).2.2.2
  have a₀ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 256 by positivity) le_rfl).2.2.2
  have a₃ := ((mono_counted n).fresh _ _ M _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 384 by positivity)).2.2.2
  have a₄ := collide_counted n c (show (0 : ℝ) ≤ 1 / 2 ^ 496 by positivity)
  have a₅ : (0 : ℝ) ≤ 9 * secrets G M ^ 2 / 2 ^ 513 := by positivity
  have a₆ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := by positivity
  have p₃ : (0 : ℝ) ≤ 2 ^ 17 * M ^ 2 / 2 ^ 256 := by positivity
  have p₄ : (0 : ℝ) ≤ 2 ^ 8 * M ^ 2 * G.n / 2 ^ 512 := by positivity
  have p₅ : (0 : ℝ) ≤ M / 2 ^ 183 := by positivity
  unfold addedTerm; linarith
end MoulinHelped.Sealed.OnBytes.ChosenMoves
