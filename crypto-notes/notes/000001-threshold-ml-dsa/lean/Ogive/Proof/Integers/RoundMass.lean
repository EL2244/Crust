import Ogive.Proof.Plan.Grid
import RimeCapped.Proof.Basics
/-! # The masses of the law of Round -/
noncomputable section
namespace Ogive.Ints.Round
open Classical Finset Common
open scoped ENNReal

/-! ## Partial sums -/
theorem take_succ_sum (W : List ℕ) (i : ℕ) : (W.take (i + 1)).sum = (W.take i).sum + W[i]! := by
  rw [List.take_add_one, List.sum_append, List.getElem!_eq_getElem?_getD]
  cases W[i]? <;> simp
theorem take_mono (W : List ℕ) : Monotone fun i => (W.take i).sum :=
  monotone_nat_of_le_succ fun i => by rw [take_succ_sum]; exact Nat.le_add_right _ _
theorem take_sum_eq (W : List ℕ) : ∀ n, (W.take n).sum = ∑ i ∈ range n, W[i]!
  | 0 => by simp
  | n + 1 => by rw [take_succ_sum, take_sum_eq W n, sum_range_succ]
/-- The number of partial sums that do not pass U. -/
def passed (W : List ℕ) (n U : ℕ) : ℕ := #{i ∈ range n | (W.take (i + 1)).sum ≤ U}
theorem passed_le (W : List ℕ) (n U : ℕ) : passed W n U ≤ n := (card_filter_le _ _).trans_eq (card_range n)
theorem lt_passed {W : List ℕ} {n U i : ℕ} (hi : i < n) : i < passed W n U ↔ (W.take (i + 1)).sum ≤ U := by
  refine ⟨fun h => by_contra fun c => h.not_ge ?_, fun h => ?_⟩
  · refine (card_le_card fun j hj => mem_range.2 ?_).trans_eq (card_range i)
    by_contra l
    exact c ((take_mono W (by omega)).trans (mem_filter.1 hj).2)
  · refine (card_range (i + 1)).ge.trans (card_le_card fun j hj => mem_filter.2 ⟨mem_range.2 ?_, le_trans (take_mono W ?_) h⟩) <;>
      have := mem_range.1 hj <;> omega
theorem passed_eq {W : List ℕ} {n U i : ℕ} (hi : i < n) : passed W n U = i ↔ (W.take i).sum ≤ U ∧ U < (W.take (i + 1)).sum := by
  have a := lt_passed (W := W) (U := U) hi
  cases i with
  | zero => simp only [List.take_zero, List.sum_nil, zero_le, true_and]; omega
  | succ i => have b := lt_passed (W := W) (U := U) (show i < n by omega); omega
theorem card_between {M a b : ℕ} (hb : b ≤ M) : #{U : Fin M | a ≤ U.val ∧ U.val < b} = b - a := by
  rw [← Nat.card_Ico, ← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨⟨x, h.2.trans_le hb⟩, h, rfl⟩⟩
theorem mean_between {M a b : ℕ} [NeZero M] (hb : b ≤ M) :
    mean (unif (Fin M)) (fun U => ind (a ≤ U.val ∧ U.val < b)) = ((b - a : ℕ) : ℝ≥0∞) / M := by
  rw [mean_unif, Fintype.card_fin, ← card_between hb, card_filter, Nat.cast_sum]
  refine congrArg (· / _) (sum_congr rfl fun U _ => ?_)
  unfold ind; split_ifs <;> simp

/-! ## The window -/
variable (γ : Grid) (A : ℕ)
theorem nth_inj {i j : ℕ} (e : nth γ A i = nth γ A j) : i = j := by
  unfold nth at e
  split_ifs at e <;> omega
/-- The points that Round can give. -/
def window : Finset ℤ := (range (2 * γ.h)).image (nth γ A)
theorem card_window : #(window γ A) ≤ 2 * γ.h := card_image_le.trans_eq (card_range _)
theorem round_passed (U : ℕ) : γ.round A U =
    if passed (γ.weights A) (2 * γ.h) U = 2 * γ.h then none else some (nth γ A (passed (γ.weights A) (2 * γ.h) U)) := rfl
theorem law_off {k : ℤ} (hk : k ∉ window γ A) : law γ A (some k) = 0 := by
  rw [law, RimeCapped.map_apply', mean_ind_eq_zero]
  intro U _ e
  rw [round_passed] at e
  split_ifs at e with c
  exact hk (mem_image.2 ⟨_, mem_range.2 ((passed_le _ _ _).lt_of_ne c), Option.some.inj e⟩)
theorem law_point (hs : ((γ.weights A).take (2 * γ.h)).sum ≤ 2 ^ 112) {i : ℕ} (hi : i < 2 * γ.h) :
    law γ A (some (nth γ A i)) = .ofReal (((γ.weights A)[i]! : ℕ) / 2 ^ 112) := by
  have e (U : ℕ) : γ.round A U = some (nth γ A i) ↔ ((γ.weights A).take i).sum ≤ U ∧ U < ((γ.weights A).take (i + 1)).sum := by
    rw [← passed_eq hi, round_passed]
    split_ifs with c
    · exact iff_of_false nofun (by omega)
    · exact ⟨fun h => nth_inj γ A (Option.some.inj h), fun h => by rw [h]⟩
  rw [law, RimeCapped.map_apply', mean_congr _ fun U _ => ind_congr (e U.val), mean_between (b := (List.take (i + 1) _).sum) ((take_mono _ hi).trans hs),
    take_succ_sum, Nat.add_sub_cancel_left, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast (2 ^ 112), Nat.cast_pow, Nat.cast_ofNat]
end Ogive.Ints.Round
