import Glaze.Counted.Statement.Rows
/-! # The rows: arithmetic on the tables -/
namespace Glaze.Game.Joined.Counted
open Finset

theorem budget : Budget := by unfold Budget; decide +kernel
theorem figures : Figures := by unfold Figures; decide +kernel
theorem ranges : Ranges := by unfold Ranges; decide +kernel
/-- The weights for one signer, times `2²⁴ D κ̄`. -/
def singles : List (ℕ × List ℤ) := [(171, [2518524192, 674682464, 327257928]), (172, [2541742528, 673074704, 327487248]), (173, [1522301696, 1196325008, 108938976]),
  (174, [5304751104, 1798962560, 218103808]), (175, [1881474048, 2927320960, 16777216]), (176, [366767784, 358302436]), (177, [1075628368, 91960264]), (178, [27250356, 24470980]),
  (181, [2775002240, 543469208, 381951696]), (182, [2440819360, 719277016, 308903192]), (183, [5060476160, 1888217184, 201326592]), (184, [2440430848, 2744205152, 50331648]),
  (185, [495484032, 311683904]), (186, [729490608, 222351160])]
/-- Equation (1′) at `t = m`, `m - 1`, … fixes one weight after the other. -/
theorem unique {κ : Class} (top : κ.top ≤ κ.m) (fold : ∀ z ∈ Icc 1 κ.top, κ.fold z ≠ 0) {γ γ' : ℕ → ℚ} (h : κ.Balanced γ) (h' : κ.Balanced γ') (z : ℕ) : z ∈ Icc 1 κ.top → γ z = γ' z := by
  induction z using Nat.strong_induction_on with | _ z ih => ?_
  intro hz
  obtain ⟨z1, z2⟩ := mem_Icc.1 hz
  have t : κ.m - z + 1 ∈ Icc 1 κ.m := mem_Icc.2 (by omega)
  have e := sub_eq_zero.2 ((h _ t).trans (h' _ t).symm)
  rw [← sum_sub_distrib, sum_eq_single_of_mem z hz fun y hy ne => ?_, ← sum_sub_distrib, sum_eq_single_of_mem 1 (mem_Icc.2 ⟨le_rfl, z1⟩) fun j _ ne => by simp [Class.weight, ne], ← mul_sub] at e
  · simp only [Class.weight, if_true, show κ.m - (κ.m - z + 1) = z - 1 by omega, Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, mul_one] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (fold z hz)))
  · rw [← sum_sub_distrib]
    refine sum_eq_zero fun j _ => ?_
    by_cases one : j = 1
    swap; · simp [Class.weight, one]
    subst one
    rcases lt_or_gt_of_ne ne with c | c
    · simp [Class.weight, ih y c hy]
    · rw [Nat.choose_eq_zero_of_lt (show κ.m - (κ.m - z + 1) < y - 1 by omega)]; simp
theorem keys : Keys := by
  have : ∀ x ∈ table, (let κ := x.key; let γ (z : ℕ) : ℚ := (((singles.lookup x.size.number).getD []).getD (z - 1) 0 : ℤ) / κ.whole
      κ.Balanced γ ∧ |1000 * κ.variance γ κ.α - x.printed.rest.1| ≤ 1 / 2 ∧ |1000 * κ.variance γ κ.α' - x.printed.rest.2| ≤ 1 / 2 ∧ κ.largest γ κ.α x.width.1 < 2 ^ 52 ∧ κ.largest γ κ.α' x.width.2 < 2 ^ 52) ∧
      (x.key.top ≤ x.key.m ∧ ∀ z ∈ Icc 1 x.key.top, x.key.fold z ≠ 0) ∧
      x.key.D ≤ 2520 ∧ x.key.D.Coprime 1048573 ∧ 1 ≤ x.width.1 ∧ ∀ z ∈ Icc 1 x.key.top, 4 < Class.steps x.key.α x.width.1 z ∧ 4 < Class.steps x.key.α' x.width.2 z := by
    unfold Class.Balanced; decide +kernel
  exact fun x hx => have ⟨a, b, c⟩ := this x hx; ⟨⟨_, a⟩, fun _ _ => unique b.1 b.2, c⟩

end Glaze.Game.Joined.Counted
