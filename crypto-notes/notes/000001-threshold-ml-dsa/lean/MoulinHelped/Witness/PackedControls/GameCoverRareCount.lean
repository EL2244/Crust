import MoulinHelped.Witness.PackedControls.GameCoverRarePlan
import MoulinHelped.Witness.PackedControls.GameCoverRareZeros
open Shared.Gauss Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover.Rare
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem width_tc : width tc = 4 := rfl
theorem rest_tc : rest tc false = 5632 := by decide

theorem place_facts {e : ℕ} (he : e < Packed.roots tc) :
    rest tc false + e < (count tc false).1 ∧ (rest tc false + e) / width tc < 2 ^ 21 ∧
      (rest tc false + e) / width tc < Check.ceilDiv (count tc false).1 (width tc) := by
  have h1 := Find.start_le tc
  have h2 := Fit.count_false' tc
  have hp : rest tc false + e < (count tc false).1 := by omega
  refine ⟨hp, ?_, lt_per' (by rw [width_tc]; decide) hp⟩
  rw [width_tc, rest_tc]; rw [roots_tc] at he; omega

theorem point_one : ∀ r, ((Gc.point s0' : Twin) ^ r).1 = 1 := fun r => by
  rw [Prod.pow_fst, show (Gc.point s0' : Twin).1 = 1 by simp [Gc, s0'], one_pow]

theorem zero_rare (δ : Party Gc → ℕ → Pair) {e : ℕ} (he : e < Packed.roots tc) :
    avg (unif (Table Gc)) (fun T => if (points tc bad (oT bareCopy T δ bad) false (rest tc false + e)).1 = 0
      then (1 : ℝ≥0∞) else 0) ≤ (1 : ℝ≥0∞) / Fintype.card Fp := by
  obtain ⟨hp, hg, hgp⟩ := place_facts he
  have hpt : ∀ T, (points tc bad (oT bareCopy T δ bad) false (rest tc false + e)).1 =
      Hs T (dRound δ) (rest tc false + e) + (outputs tc (fun _ => (1 : Vals)) (rest tc false + e)).1 :=
    fun T => bad_point δ T hp hg
  simp only [hpt]
  rcases Nat.lt_or_ge ((rest tc false + e) / width tc % 5) 3 with hA | hB
  · simp only [H_low _ _ hA, zero_add, if_neg (ones_ne _), Tool.Hyb.avg_const]
    exact zero_le
  · have h34 : (rest tc false + e) / width tc % 5 = 3 ∨ (rest tc false + e) / width tc % 5 = 4 := by omega
    rw [Find.avg_unif_shifts _ fun y : Fp => Dz ((rest tc false + e) / width tc) y]
    refine (Tool.Hyb.avg_mono _ fun T => ?_).trans (Tool.Hyb.avg_const _ _).le
    simp only [H_shift T (dRound δ) h34 hg hgp, point_one, one_mul]
    refine ENNReal.div_le_div_right ?_ _
    rw [Finset.sum_boole]
    have hw := weight_ne h34
    exact_mod_cast card_le_one.2 fun a ha b hb => by
      have ea := (mem_filter.1 ha).2
      have eb := (mem_filter.1 hb).2
      exact mul_left_cancel₀ hw (by linear_combination ea - eb)

theorem pointRare : PointRare := fun δ => by
  have hpt : ∀ T, (if PointZero δ T then (1 : ℝ≥0∞) else 0) ≤ ∑ e ∈ range (Packed.roots tc),
      (if (points tc bad (oT bareCopy T δ bad) false (rest tc false + e)).1 = 0 then (1 : ℝ≥0∞) else 0) := by
    intro T
    split_ifs with h
    · obtain ⟨e, he, hz⟩ := h
      refine le_trans (le_of_eq (if_pos hz).symm) (single_le_sum (f := fun e =>
        if (points tc bad (oT bareCopy T δ bad) false (rest tc false + e)).1 = 0 then (1 : ℝ≥0∞) else 0)
        (fun _ _ => zero_le) (mem_range.2 he))
    · exact zero_le
  calc avg (unif (Table Gc)) (fun T => if PointZero δ T then (1 : ℝ≥0∞) else 0)
      ≤ avg (unif (Table Gc)) (fun T => ∑ e ∈ range (Packed.roots tc),
        (if (points tc bad (oT bareCopy T δ bad) false (rest tc false + e)).1 = 0 then (1 : ℝ≥0∞) else 0)) :=
        Tool.Hyb.avg_mono _ hpt
    _ = ∑ e ∈ range (Packed.roots tc), avg (unif (Table Gc)) (fun T =>
        if (points tc bad (oT bareCopy T δ bad) false (rest tc false + e)).1 = 0 then (1 : ℝ≥0∞) else 0) :=
        Find.avg_finset_sum _ _ _
    _ ≤ ∑ _e ∈ range (Packed.roots tc), (1 : ℝ≥0∞) / Fintype.card Fp := sum_le_sum fun e he => zero_rare δ (mem_range.1 he)
    _ = (Packed.roots tc : ℝ≥0∞) / Fintype.card Fp := by rw [sum_const, card_range, nsmul_eq_mul, mul_one_div]
end MoulinHelped.Packed.Ablation.Game.Cover.Rare
