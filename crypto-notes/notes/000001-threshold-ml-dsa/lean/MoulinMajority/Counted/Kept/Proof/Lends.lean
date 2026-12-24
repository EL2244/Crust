import Cost.Proof.Table
import Moulin.Counted.Fits
import MoulinMajority.Counted.Forgery
import MoulinMajority.Proof.Packed.Base
namespace MoulinMajority.Counted.Kept.Base
end MoulinMajority.Counted.Kept.Base
open MoulinMajority.Counted.Forgery
noncomputable section
set_option exponentiation.threshold 1100
namespace Cost.Circuit
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val
open Cost.Data (code)

theorem _root_.MoulinMajority.Counted.Kept.Base.bits_full (n : ℕ) : ∃ v, (Shape.bits n).Holds v := ⟨num 0, bits_iff'.2 (Nat.zero_le _)⟩
theorem _root_.MoulinMajority.Counted.Kept.Base.rows_full {u : Shape} (h : ∃ v, u.Holds v) : ∀ n, ∃ v, (rows n u).Holds v
  | 0 => ⟨_, rfl⟩ | n + 1 => let ⟨a, p⟩ := h; let ⟨b, q⟩ := rows_full h n; ⟨pair a b, p, q⟩
theorem _root_.MoulinMajority.Counted.Kept.Base.answer_full (ρ j : ℕ) : ∃ v, (answer ρ j).Holds v := by
  rcases j with _ | _ | _ | j
  · exact ⟨_, out_holds 0⟩
  · exact ⟨_, matrix_holds 0⟩
  · rw [show 0 + 1 + 1 = 2 from rfl, answer_two]
    exact MoulinMajority.Counted.Kept.Base.rows_full (MoulinMajority.Counted.Kept.Base.bits_full 513) 3840
  · exact MoulinMajority.Counted.Kept.Base.bits_full ρ
theorem _root_.MoulinMajority.Counted.Kept.Base.lent_full (ρ σ : ℕ) : (lent ρ σ).Full := fun j t u h => by
  match j, h with
  | none, h => obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact MoulinMajority.Counted.Kept.Base.answer_full ρ i
  | some 1, h =>
    change (if t.right.width ≤ 32 then some (Shape.bits _) else none) = some u at h
    split_ifs at h; exact Option.some.inj h ▸ MoulinMajority.Counted.Kept.Base.bits_full _
  | some 2, h => exact Option.some.inj h ▸ MoulinMajority.Counted.Kept.Base.answer_full ρ 1
  | some 3, h => simp only [lent, Option.some.injEq] at h; exact h ▸ MoulinMajority.Counted.Kept.Base.answer_full ρ 2
  | some 5, h => exact Option.some.inj h ▸ MoulinMajority.Counted.Kept.Base.answer_full ρ 3
  | some 0, h | some 4, h | some (_ + 6), h => cases h
theorem _root_.MoulinMajority.Counted.Kept.Base.lends_full (below : Bool) : (lends below).Full := fun j t u h => by
  simp only [lends] at h
  split_ifs at h; exact MoulinMajority.Counted.Kept.Base.lent_full _ _ j t u h
end Cost.Circuit
