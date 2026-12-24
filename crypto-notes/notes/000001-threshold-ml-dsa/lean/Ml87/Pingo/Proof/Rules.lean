import Ml87.Pingo.Statement.Rules
/-! # The phase of the start -/
namespace Ml87.Pingo.Proof
open Common _root_.JointTest

theorem phase_of {y m : ℕ} (h : y * 65536 + m = m * 8380417) (small : m < 2 * 65536) :
    (y % 8380417 * 65536 + 4190208) / 8380417 % 65536 = m % 65536 := by
  rcases lt_or_ge y 8380417 with c | c
  · rw [Nat.mod_eq_of_lt c, Nat.div_eq_of_lt_le (k := m) (by omega) (by omega)]
  · rw [show y % 8380417 = y - 8380417 by omega, Nat.div_eq_of_lt_le (k := m - 65536) (by omega) (by omega)]
    omega
theorem startPhase : StartPhase := by
  intro b h9 h11 T hT x i
  have hx : (x i).val < 2 ^ b := ZMod.val_lt _
  simp only [phase, summed, ZMod.val_natCast]
  generalize (x i).val = v at hx
  refine (ZMod.natCast_eq_natCast_iff' _ _ _).2 (phase_of ?_ ?_) <;> interval_cases b <;> norm_num [width, q] at hx ⊢ <;> omega
end Ml87.Pingo.Proof
