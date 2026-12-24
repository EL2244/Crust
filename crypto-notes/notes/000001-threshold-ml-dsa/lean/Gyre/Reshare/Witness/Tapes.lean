import Gyre.Reshare.Witness.Begin
import Gyre.Engine.Witness.Tapes
import Gyre.Engine.Proof.Lift
/-! # Coins that give any tape -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header)
variable {p : Setup}

/-- The honest dealers have coins for any values of the tape. -/
theorem realize (c : Committee p) (hc : c.Ok) (τ : ℕ → Fq) : ∃ d : Party p → Rows p (Poly p), ∀ (ω : Coins p) (task : Task p) (M : Members p),
    task.com = c → (∀ i ∈ honest c, ω.of ((M i).getD 0) = d i) → ∀ x < size (task, M) (honest c),
      tapeClear ω (task, M) (honest c) (whole ω task M).h x = τ x := by
  obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq (s := honest c) (Nat.sub_le _ c.f)
  obtain ⟨sol, hs⟩ := exists_solve c.point A (hc.inj fun i hi => (mem_honest.1 (hA hi)).1) _ hcard
  refine ⟨fun i t _ => if i ∈ A then sol (fun g => τ (g + (#(honest c) - c.f) * t)) i else 0, fun ω task M hcm h x hx => ?_⟩
  subst hcm
  have hd : 0 < #(honest task.com) - task.com.f := Nat.pos_of_ne_zero fun e => by simp [size, e] at hx
  have ht : x / (#(honest task.com) - task.com.f) < rowsOf (task, M) := Nat.div_lt_of_lt_mul (by simpa [size, mul_comm] using hx)
  have hr : rowsOf (task, M) ≤ p.rows := min_le_left _ _
  rw [← Nat.mod_add_div x (#(honest task.com) - task.com.f), ← hs (fun g => τ (g + _)) _ (Nat.mod_lt _ hd), Nat.mod_add_div]
  simp only [tapeClear, tapePoly, eval_finsetSum, eval_mul, eval_C, size]
  rw [← sum_subset hA fun i hi hi' => ?_]
  · refine sum_congr rfl fun i hi => ?_
    rw [Engine.nth_lt _ _ (by omega)]
    simp only [rowPoly, whole, if_pos (hA hi), header, Option.bind_some, Option.map_none]
    rw [Engine.Poly.eval_zero_poly]
    simp only [dealt, h i (hA hi), trim, Committee.cut, if_pos hi]
    rw [if_neg (by omega)]
    simp [Committee.cut]
  · rw [Engine.nth_lt _ _ (by omega)]
    simp only [rowPoly, whole, if_pos hi, header, Option.bind_some, Option.map_none]
    rw [Engine.Poly.eval_zero_poly]
    simp only [dealt, h i hi, trim, Committee.cut, if_neg hi']
    split <;> simp [Committee.cut]
end Gyre.Reshare.Witness
