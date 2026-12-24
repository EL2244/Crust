import RimeCapped.Levers.Earned.Any.Witness.Claims
import RimeCapped.Levers.Earned.Witness.Rows
/-! # Row 5 admits a pair, and half the price passes the count -/
noncomputable section
namespace RimeCapped.Levers.Earned.AnySet.Wit
open Classical Finset Function Real Common Levers.Row
open Levers.Wit (flat expo)

theorem rowsAdmit : RowsAdmit := fun r hr t I k => by
  show (r.row t).Admissible I flat
  have key (a : 0 < r.fm ∧ r.fm ≤ 2 ^ 16 ∧ 16 ≤ r.fe) := fun pos L1 L2 sum => Levers.Wit.admissible_of Earned.Wit.flat_narrow (ρ := r.row t) rfl rfl (I := I)
    k (v1 := r.shape.m0 * (r.X1 / 2 ^ 20)) (v2 := r.shape.m0 * (r.X2 / 2 ^ 20))
    (δ := r.chi * (1 - 0) ^ 2 / (2 ^ 40 / r.bB) - r.chi * (1 - 0) ^ 2 / (2 ^ 40 / r.bA))
    rfl rfl rfl rfl (add_sub_cancel _ _) rfl pos L1 L2 (le_trans sum (sub_le_sub_left (RimeCapped.Wit.log_le a.1 a.2.1 a.2.2) (r.nr / 2 ^ 16)))
  simp only [rows, List.mem_singleton] at hr
  subst hr
  exact key (by decide) (by norm_num [RimeCapped.Any.sevenOfTen]) (by norm_num [RimeCapped.Any.sevenOfTen]) (by norm_num [RimeCapped.Any.sevenOfTen])
    (by norm_num [expo, RimeCapped.Any.sevenOfTen])
theorem halved : Halved := fun r hr => by
  have h : ∀ r ∈ rows, 1 ≤ r.D / 2 ∧ r.K + r.D / 2 ≤ r.C + 1 ∧ 2 ^ 44 / r.K * r.K ≤ 2 ^ 44 ∧ 2 ^ 44 / r.D < 2 ^ 44 / r.K * r.K / (r.D / 2) := by decide
  obtain ⟨h1, h2, h3, h4⟩ := h r hr
  obtain ⟨w, a, b, c, d⟩ := RimeEarned.Wit.reached.1 r.K ⟨r.D / 2, r.C, 4⟩ h1 h2 (2 ^ 44 / r.K)
  exact ⟨w, a, b ▸ h3, c, d ▸ h4⟩
end RimeCapped.Levers.Earned.AnySet.Wit
