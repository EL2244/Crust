import Ml87.Glaze.Joined.Proof.Whole.Unseeded
import Ml87.Glaze.SmallPool.Statement.Unseeded
import Ml87.Glaze.SmallPool.Proof.Session.Main
-- At the constants of ML-DSA-87.
/-! # The bound with a dealer that draws directly, from its parts -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares.Unseeded
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Real
open Finset hiding image
open Joined.Unseeded (strict deaf deafDrawn)
set_option exponentiation.threshold 2100

attribute [local irreducible] solver in
theorem closed : Closed := by
  intro ρ row L ok cut more Γ r R Qa Qs q qM C U j A n rate sub c qa qs cap n' A' B
  have sp := specified listSound Pingo.Scores.Twist.specNearHaar figured Heavy.specifies row ok cut more q qM rate qa qs
  have a₀ : strict n C A = advantage₇ n C ((scheme₇ _).swap.run A) := Ml87.Glaze.Swap.exact (deaf ..) ..
  obtain ⟨a₁, c₁⟩ := names Γ (argued Γ _) C n ((scheme₇ _).swap.run A) fun x => ⟨Refused.swap_law (fun _ _ _ => rfl) (c x).1, Refused.swap_law (fun _ _ _ => rfl) (c x).2⟩
  rw [sameCaps] at a₁
  obtain ⟨a₂, c₂⟩ := argues Γ _ C n.unnamed _ sp.lines sp.dealer (nearHaarTamed _ sp.rotation) rfl (ordered Γ C r) c₁
  obtain ⟨a₃, c₃⟩ := toSession Γ realTest C r n' A' sp.lines (few_of sp.lines.1 sub)
  have calls := total_calls n
  obtain ⟨a₄, c₄⟩ := Joined.Unseeded.boarded (n := n'.delayed) j ⟨sp.lines, sp.rotation, sp.dealer, sp.covers, sp.figures, sp.caps⟩ sub (c₃ c₂) (calls.trans cap)
  refine ⟨?_, fun o k => Law.calls_mono (c₄ o k) (Nat.add_le_add_right calls _)⟩
  have p := Joined.Unseeded.in_print trialFigures sp (hardness U B)
  have n₀ : 0 ≤ nameLoss n := by unfold nameLoss; positivity
  have sum {w v u m p t e f k a b i : ℝ} (h₀ : w ≤ v + m) (h₁ : v ≤ u + p) (h₂ : u ≤ t + e + f * (k + a)) (h₃ : a ≤ b) (h₄ : m + p + b ≤ i) (h₅ : 1 ≤ f) (h₆ : 0 ≤ m) (h₇ : 0 ≤ p) :
      w ≤ (t + e + f * (k + 0) - e) + e + f * i := by nlinarith
  exact sum (a₀.trans_le a₁) a₂ a₃ a₄ p (one_le_factor r) n₀ (proofLoss_nonneg ..)
attribute [local irreducible] solver in
theorem withCode : WithCode := by
  intro ρ row L ok cut more reciprocal root starts Γ r R Qa Qs q qM C U j A n rate sub c qa qs cap n' A' B
  have sp := specified listSound Pingo.Scores.Twist.specNearHaar figured Heavy.specifies row ok cut more q qM rate qa qs
  have a₀ : strict n C A = advantage₇ n C ((scheme₇ _).swap.run A) := Ml87.Glaze.Swap.exact (deafDrawn ..) ..
  obtain ⟨a₁, c₁⟩ := names Γ _ C n ((scheme₇ _).swap.run A) fun x => ⟨Refused.swap_law (fun _ _ _ => rfl) (c x).1, Refused.swap_law (fun _ _ _ => rfl) (c x).2⟩
  have a₅ := redraws Γ _ _ C n.unnamed (9 * n.Qa) (unnamed C n.Qa n.Qs ((scheme₇ _).swap.run A)) (2⁻¹ ^ 209) 16384 _ _ sp.dealer (recastCounts.2 Γ C _ sp.lines) (by positivity) (by norm_num)
    (price_nonneg (2 ^ (-44.4 : ℝ))) ⟨fun t _ => coded_near sp.lines starts t, testPriced.1 _ (2⁻¹ ^ 94) (by positivity) testMeets⟩
  rw [sameCaps] at a₅
  obtain ⟨a₂, c₂⟩ := argues Γ _ C n.unnamed _ sp.lines sp.dealer (nearHaarTamed _ sp.rotation) rfl (ordered Γ C r) (redrawnCounts Γ _ _ _ _ c₁)
  obtain ⟨a₃, c₃⟩ := toSession Γ realTest C r n' A' sp.lines (few_of sp.lines.1 sub)
  have calls := total_calls n
  obtain ⟨a₄, c₄⟩ := Joined.Unseeded.boarded (n := n'.delayed) j ⟨sp.lines, sp.rotation, sp.dealer, sp.covers, sp.figures, sp.caps⟩ sub (c₃ c₂) (calls.trans cap)
  refine ⟨?_, fun o k => Law.calls_mono (c₄ o k) (Nat.add_le_add_right calls _)⟩
  have p := Joined.Unseeded.in_print trialFigures sp (hardness U B)
  have n₀ : 0 ≤ nameLoss n := by unfold nameLoss; positivity
  have up {v u m p t e f k a b i : ℝ} (h₁ : v ≤ u + p) (h₂ : u ≤ t + e + f * (k + a)) (h₃ : a ≤ b) (h₄ : m + p + b ≤ i) (h₅ : 1 ≤ f) (h₆ : 0 ≤ m) (h₇ : 0 ≤ p) :
      v ≤ (t + e + f * (k + 0) - e) + e + f * i := by nlinarith
  have a₆ := a₅.trans (redrawn_mono (by norm_num) ENNReal.toReal_nonneg
    ((up a₂ a₃ a₄ p (one_le_factor r) n₀ (proofLoss_nonneg ..)).trans (le_max_right (2⁻¹ ^ 192) _)))
  have a₇ := a₆.trans (samplerFigures n qa (ρ.N - #C) ((Nat.sub_le ..).trans (OnLines.narrow sp.lines).2.2) _ (le_max_left ..)).1
  have sum {w v m s t y : ℝ} (h₀ : w ≤ v + m) (h₁ : v ≤ s + t + y) : w ≤ m + s + t + y := by linarith
  exact sum (a₀.trans_le a₁) a₇

end Glaze.Game.Joined.OnEngine.Squares.Unseeded
