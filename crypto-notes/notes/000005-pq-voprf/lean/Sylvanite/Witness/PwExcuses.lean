import Sylvanite.Proof.Math.Passwords.LiveKit
/-!
When a tally has an excuse to refuse `i`: once its clock is not ahead of now, exactly when it was emptied, and never
with no lost unit of `i`.
-/
namespace Sylvanite.Pw.Limit
variable {r : Rate} {t₀ t₁ now : ℕ} {L L' : Ledger} {b : Tally} {i : ℕ}

theorem excuses_iff (he : 0 < r.every) (h : b.clock ≤ now) : b.Excuses r now i ↔ b.Emptied r now i := by
  simp only [Tally.Excuses, Tally.Emptied, max_eq_right h, allowance, min_self]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  generalize List.countP _ b.lost = k
  have := Nat.div_add_mod (now - t) r.every
  have := Nat.mod_lt (now - t) he
  constructor <;> intro x
  · by_contra z
    have : r.every * (k + 1) ≤ r.every * (r.burst + (now - t) / r.every) := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add, mul_add, mul_comm _ r.burst] at *; omega
  · have := Nat.mul_le_mul_left r.every x
    rw [mul_add, mul_comm _ r.burst] at *; omega

/-- With no lost unit and a clock that went forward there is no excuse. -/
theorem no_excuse (he : 0 < r.every) (hb : 0 < r.burst) (h : b.clock ≤ now) (z : ∀ x ∈ b.lost, x.1 ≠ i) :
    ¬ b.Excuses r now i := by
  rw [excuses_iff he h]
  rintro ⟨t, -, x⟩
  rw [List.countP_eq_zero.2 fun y hy => by simp [z y hy]] at x
  simp only [allowance, min_self] at x; generalize (now - t) / r.every = d at x; omega

end Sylvanite.Pw.Limit
