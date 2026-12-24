import Ogive.Proof.Plan.Attempt
/-! # Verdict bits -/
namespace Ogive

theorem val_sub_circle {n : ℕ} [NeZero n] (v r : ZMod n) :
    (v - r).val = if r.val ≤ v.val then v.val - r.val else v.val + n - r.val := by
  have hr := ZMod.val_lt r
  have hv := ZMod.val_lt v
  split_ifs with h
  · exact ZMod.val_sub h
  · have : v - r = ((v.val + n - r.val : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [this, ZMod.val_cast_of_lt (by omega)]
theorem verdicts : Verdicts := by
  intro ρ E r hlo hE
  have hr : r.val < ρ.G := ZMod.val_lt r
  unfold Row.hi at *
  refine ⟨fun v => ?_, fun n h1 h2 => ?_⟩
  · have hv : v.val < ρ.G := ZMod.val_lt v
    have m : (r.val + E + ρ.lo) % ρ.G = if ρ.G ≤ r.val + E + ρ.lo then r.val + E + ρ.lo - ρ.G else r.val + E + ρ.lo := by
      split_ifs with h
      · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [Row.verdict, val_sub_circle, m]
    split_ifs <;> first | rfl | omega
  · have e : r + n + ρ.lo - r = (((n + ρ.lo).toNat : ℕ) : ρ.Circle) := by
      rw [← Int.cast_natCast (R := ρ.Circle) (n + ρ.lo).toNat, Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [Row.verdict, e, ZMod.val_cast_of_lt (by omega)]
    split_ifs with h
    · exact iff_of_true rfl (by omega)
    · exact iff_of_false zero_ne_one (by omega)
end Ogive
