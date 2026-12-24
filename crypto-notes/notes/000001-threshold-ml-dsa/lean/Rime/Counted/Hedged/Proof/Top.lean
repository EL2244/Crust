import Rime.Counted.Hedged.Proof.Claims
import Rime.Counted.Hedged.Proof.Cover
import Rime.Counted.Proof.Rows
open Rime.Counted.Forgery Rime.Counted.Hedged.Numbers Rime.Counted.Numbers
noncomputable section
namespace Rime.Counted.Hedged
open Rime.Counted Rime.Counted.Join
theorem forges : Forges Numbers.table := fun x D H use j => by
  have h : 0 < x.ρ.n ∧ x.ρ.t - 1 ≤ x.ρ.n := (by decide : ∀ ρ ∈ Rime.rows, 0 < ρ.n ∧ ρ.t - 1 ≤ ρ.n) _ H.row
  have s := same (ans := Join.bare) x h
  have b : perms (toy x.ρ h) 1 .all = perms x 1 .all := congrArg Nums.perms s
  have e : dearest (toy x.ρ h) = dearest x := by with_unfolding_all rfl
  have a : hed (toy x.ρ h) = hed x := by simp only [hed, hedRates, e]
  have k := hed_covered x.ρ H.row
  rw [onRow, onRow, dif_pos h, dif_pos h] at k
  exact hed_solved H (mark_holds x) (hed_holds x) le_rfl (a ▸ b ▸ k) use j
theorem rows_hold : Numbers.Rows := ⟨Numbers.rows_hold, fun x y h r hr w d => (most_worst w d _).trans (by
  clear w d; revert r; generalize x.ρ = ρ at h; revert ρ; decide +kernel)⟩
/-- Rime's counted theorem under EUF-CMA of the hedged signer. -/
theorem claims : Numbers.Claims :=
  ⟨claims_of Join.parts forges fun ρ i e => funext fun n => by simp only [Numbers.table, if_neg e, Nat.add_zero], rows_hold⟩
end Rime.Counted.Hedged
