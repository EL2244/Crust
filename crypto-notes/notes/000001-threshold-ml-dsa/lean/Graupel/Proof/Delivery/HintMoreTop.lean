import Graupel.Proof.Delivery.HintBridge
import Graupel.Proof.Delivery.HintFar
import Graupel.Proof.Delivery.HintGeometry
import Graupel.Proof.Delivery.HintModelled
import Graupel.Proof.Delivery.HintMoreJoin
import Graupel.Proof.Delivery.HintRecount
import Graupel.Proof.Delivery.HintShort
import Graupel.Proof.Delivery.HintSmooth
import Graupel.Proof.Delivery.HintSmoothMore
import Graupel.Proof.Delivery.HintSpans
import Graupel.Proof.Delivery.HintTwice
/-! # Graupel: the larger factor for the hint, for committees of up to 128 signers -/
noncomputable section
namespace Graupel.Luck.Hint.More
open Finset Common
open scoped BigOperators
set_option exponentiation.threshold 800

theorem table_sorted : ∀ d < 122, table.getD d 0 ≤ table.getD (d + 1) 0 := by decide +kernel
theorem tabled_mono : Monotone (tabled table) := monotone_nat_of_le_succ fun d => by
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (by norm_num)
  rcases Nat.lt_or_ge d 122 with h | h
  · rw [min_eq_left h.le, min_eq_left h]; exact table_sorted d h
  · rw [min_eq_right h, min_eq_right (h.trans d.le_succ)]
theorem smooth : Smooth level alpha beta := fun c i x good => by
  refine le_trans (expect_le_expect fun t _ => ?_) (smooths.1 c i x good)
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => counts.2.2.2.1 _) (by norm_num [q])
theorem hinted (n : ℕ) (L : ℝ) : Hinted n L (factor n L) ∧ Hinted n L (factorTwo n L) :=
  have a : 0 ≤ alpha := by norm_num [alpha]
  have b : 0 ≤ beta := by norm_num [beta]
  joined modelled Pairs.single Pairs.pairs Far.pairsFar counts (Weighs.weighted geometry a b smooth)
    (Twice.weighsTwo _ _ _ _ _ _ _ tabled_mono (fun d => by unfold tabled; positivity) a b (by norm_num [alpha₂])
      (by norm_num [beta₂]) (by norm_num) geometry counts.2.2.2.2 smooths.1 smooths.2) n L
/-- For large committees the lower level gives the larger factor. -/
theorem wide : Hinted 96 6.42e11 0.0059 ∧ Hinted 128 7.37e11 0.002 := by
  have h := once modelled Pairs.single Pairs.pairs Far.pairsFar (T := Hint.level) mass_level mix_low both_level
    (by norm_num [Hint.beta]) (Weighs.weighs geometry (Hint.smooths envelope))
  exact ⟨(h _ _).mono (by norm_num [Hint.alpha, Hint.beta, q]), (h _ _).mono (by norm_num [Hint.alpha, Hint.beta, q])⟩
theorem short_wide : ShortOften 96 6.42e11 0.0095 ∧ ShortOften 128 7.37e11 0.011 := by
  refine ⟨Short.short_of (θ := 0.103) (η := 0.0022) (x := 0.1148) ?_ ?_ ?_ ?_ ?_ ?_,
    Short.short_of (θ := 0.103) (η := 0.0028) (x := 0.11464) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    norm_num [Short.proxy, sum_range_succ, Nat.factorial]
/-- The factor and the chance of the typical set at five sizes of the committee. -/
theorem sizes : SpansOften 0.001 ∧ (Hinted 8 3.8e11 0.036 ∧ ShortOften 8 3.8e11 0.007) ∧
    (Hinted 32 4.51e11 0.0257 ∧ ShortOften 32 4.51e11 0.0085) ∧ (Hinted 64 5.46e11 0.0112 ∧ ShortOften 64 5.46e11 0.01) ∧
    (Hinted 96 6.42e11 0.0059 ∧ ShortOften 96 6.42e11 0.0095) ∧ Hinted 128 7.37e11 0.002 ∧ ShortOften 128 7.37e11 0.011 :=
  ⟨Span.spansOften, ⟨(hinted _ _).2.mono factors.1, Short.shorts'.1⟩, ⟨(hinted _ _).2.mono factors.2.1, Short.shorts'.2.1⟩,
    ⟨(hinted _ _).2.mono factors.2.2, Short.shorts'.2.2⟩, ⟨wide.1, short_wide.1⟩, wide.2, short_wide.2⟩
end Graupel.Luck.Hint.More
