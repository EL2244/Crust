import Refine.RimeWider.Proof.Test.Matched.Sum
/-! # The correlations of a rest within range are those of the key check -/
noncomputable section
namespace Refine.RimeWider.Matched
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open AllLive (coef)
open Finset (range sum_range_succ sum_congr Ico)
open Refine.Mldsa (read_spec set_get)

theorem part_one (r : List Long) (y : Pair) (hr : IsVec r y) (l : Fin 5) (k : Fin 256) :
    Common.part y.1 l k = poly r[l.val]! k := by
  have e : (finProdFinEquiv (l, k)).val = 256 * l.val + k.val := by simp [finProdFinEquiv, add_comm]
  have q := hr.2 (256 * l.val + k.val) (by omega)
  rw [co, show (256 * l.val + k.val) / 256 = l.val by omega, show (256 * l.val + k.val) % 256 = k.val by omega] at q
  rw [poly, q]
  unfold coef; rw [dif_pos (show 256 * l.val + k.val < 5 * 256 by omega)]
  exact congrArg y.1 (Fin.ext e)
theorem part_two (r : List Long) (y : Pair) (hr : IsVec r y) (l : Fin 6) (k : Fin 256) :
    Common.part y.2 l k = poly r[5 + l.val]! k := by
  have e : (finProdFinEquiv (l, k)).val = 256 * l.val + k.val := by simp [finProdFinEquiv, add_comm]
  have q := hr.2 (256 * (5 + l.val) + k.val) (by omega)
  rw [co, show (256 * (5 + l.val) + k.val) / 256 = 5 + l.val by omega, show (256 * (5 + l.val) + k.val) % 256 = k.val by omega] at q
  rw [poly, q]
  unfold coef
  rw [dif_neg (show ¬ 256 * (5 + l.val) + k.val < 5 * 256 by omega),
    dif_pos (show 256 * (5 + l.val) + k.val - 1280 < 6 * 256 by omega)]
  exact congrArg y.2 (Fin.ext (by rw [e]; simp; omega))
theorem clip_in {f : Fin 256 → ℤ} (h : ∀ k, |f k| ≤ 2 ^ 30) : clipf f = f := funext fun k => clampV_eq (h k)
/-- Within range the code's sums of correlations are those of the key check. -/
theorem sumCorr_eq (r : List Long) (y : Pair) (hr : IsVec r y) (hin : ∀ l < 11, ∀ j < 256, |((r[l]!).val[j]!).val| ≤ 2 ^ 30)
    (d : Fin 256) : sumCorr r 5 6 d = ∑ l : Fin 5, Rime.times (Common.part y.1 l) (Rime.conj (Common.part y.1 l)) d +
      32 * ∑ l : Fin 6, Rime.times (Common.part y.2 l) (Rime.conj (Common.part y.2 l)) d := by
  unfold sumCorr
  rw [← Fin.sum_univ_eq_sum_range (fun l => AllLive.Tie.corr (clipf (poly r[l]!)) d) 5,
    ← Fin.sum_univ_eq_sum_range (fun l => AllLive.Tie.corr (clipf (poly r[5 + l]!)) d) 6]
  have e1 : ∀ l : Fin 5, clipf (poly r[l.val]!) = Common.part y.1 l := fun l => by
    rw [clip_in (f := poly r[l.val]!) fun k => hin _ (by omega) _ k.isLt]; exact funext fun k => (part_one r y hr l k).symm
  have e2 : ∀ l : Fin 6, clipf (poly r[5 + l.val]!) = Common.part y.2 l := fun l => by
    rw [clip_in (f := poly r[5 + l.val]!) fun k => hin _ (by omega) _ k.isLt]; exact funext fun k => (part_two r y hr l k).symm
  simp only [e1, e2]
/-- The squares of coefficients 1 to 127, over Fin 256 or over numbers. -/
theorem squares_eq (a : Fin 256 → ℤ) :
    ∑ j : Fin 256 with 1 ≤ j.val ∧ j.val ≤ 127, a j ^ 2 = ∑ j ∈ Ico 1 128, a (.ofNat 256 j) ^ 2 := by
  have e : ∑ j : Fin 256, (if 1 ≤ j.val ∧ j.val ≤ 127 then a j ^ 2 else 0) =
      ∑ j ∈ range 256, (if 1 ≤ j ∧ j ≤ 127 then a (.ofNat 256 j) ^ 2 else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if 1 ≤ j ∧ j ≤ 127 then a (.ofNat 256 j) ^ 2 else 0) 256]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.ofNat_val_eq_self]
  rw [Finset.sum_filter, e, ← Finset.sum_filter]
  exact Finset.sum_congr (Finset.ext fun j => by simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega)
    fun _ _ => rfl
end Refine.RimeWider.Matched
