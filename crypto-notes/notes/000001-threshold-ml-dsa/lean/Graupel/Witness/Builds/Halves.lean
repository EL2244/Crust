import Graupel.Proof.TwoRowsWide
import Graupel.Witness.Builds.RoundingSpec
import Graupel.Witness.Delivery.EveryBlock
/-! # Graupel: builds that differ in the halves c1 of the encryptions of v and of 1 - b -/
noncomputable section
namespace Graupel.Builds
open Classical Finset Common Graupel Graupel.Luck.Every Graupel.Proof
open Graupel.Proof.Two.Actual.Wit (clear)
open Graupel.Proof.Up.Sums.Wit (small_le q6_big)
open Graupel.Proof.Bind (ones)
set_option maxRecDepth 100000
/-- Party 1 adds 1 to the half c1 of its encryptions of v and of 1 - b. -/
def moved : Evaluator := { searching with
  valueAt := fun i T b k c => searching.ctValue T b k c + if i = 1 then (0, 1) else 0
  rejectAt := fun i T b k g => searching.ctReject T b k g + if i = 1 then (0, 1) else 0 }
theorem holds_moved (r : ℝ) (ok : Coefficients) (short : ∀ i, |ok i| ≤ 1) {cap B : ℝ} (c : 1 / 2 ^ 161 ≤ cap) (b : 1 / 2 ^ 124 ≤ B) :
    HoldsConstant ((clear r + (0, 1)).1 + (clear r + (0, 1)).2 * ringElement ok) r cap B := by
  refine ⟨Up.Sums.Wit.near r, 1, ones + ok, ?_,
    Up.Sums.Wit.within_near (r' := fun _ => r) (fun _ => rfl) (fun _ => ⟨0, by simp⟩) (by decide) c, ?_⟩
  · have add : ringElement (ones + ok) = ringElement ones + ringElement ok := by
      simp only [ringElement, RingOk.element, Pi.add_apply, add_smul, sum_add_distrib, map_add]
    rw [add, Two.Rows.Wit.red_ones]
    simp only [clear, Prod.fst_add, Prod.snd_add, add_zero, zero_add, one_mul]
    ring
  · rw [finsum_eq_sum_of_fintype, ← Two.Rows.wide_sq]
    have w := Two.Rows.wide_le (v := ones + ok) (c := 4) fun i => by
      have := short i
      have o : |ones i| ≤ 1 := by unfold ones; split_ifs <;> simp
      have := abs_add_le (ones i) (ok i)
      simp only [Pi.add_apply]; push_cast; linarith
    refine pow_le_pow_left₀ (norm_nonneg _) (w.trans ?_) 2
    refine le_trans (by norm_num) (mul_le_mul b q6_big (by positivity) (le_trans (by positivity) b))
theorem moved_right {κ : Keys} (h : secretsOf κ.table = (κ.sk, κ.s, κ.Γ)) (short : ∀ i, |κ.ok i| ≤ 1) : moved.Right κ := by
  have old := searching_right h
  have block (α) : searching.eval κ.table α = ((κ.sk, κ.s, κ.Γ), α) := congrArg (·, α) h
  refine ⟨old.nonce, fun α k c i p g => ?_, fun α k c v' i j _ _ => searching_alike.product _ _ i _ _⟩
  by_cases e : i = 1
  · have block' : moved.eval κ.table α = ((κ.sk, κ.s, κ.Γ), α) := block α
    rw [block', q6]
    simp only [moved, e, if_true]
    refine ⟨holds_moved _ _ short ?_ ?_, fun g => holds_moved _ _ short ?_ ?_⟩
    · have := small_le (x := -101.49) 102 (by norm_num)
      have := one_div_le_one_div_of_le (by positivity) q6_big
      linarith
    · linarith [small_le (x := -118.55) 119 (by norm_num)]
    · linarith [small_le (x := -123) 123 (by norm_num)]
    · linarith [small_le (x := -123.9) 124 (by norm_num)]
  · have := old.test α k c i p g
    rw [searching_alike.value, searching_alike.reject] at this
    simpa only [moved, e, if_false, add_zero] using this
theorem halves : Halves := by
  refine ⟨moved, fun _ => trivial, ?_, fun T b k c => by simp [moved], fun T b k g => by simp [moved]⟩
  refine le_trans (MeasureTheory.measure_mono fun κ bad => ?_) rare
  exact fun good => bad (moved_right (secretsOf_eq good.1 good.2) good.1.ok)
end Graupel.Builds
