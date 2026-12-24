import Aggregate.Inner.Statement.Relation

open Finset Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Iop.Mod

open Aggregate.Iop.Decode hiding Shard Derived Digits Ok InRanges Shows vals phase

namespace Shape
variable {s : Shape}

theorem g_pos (hw : 0 < s.w) : 0 < s.g := Nat.div_pos (by omega) hw

theorem cover (hw : 0 < s.w) : 11 ≤ s.g * s.w := by
  have h1 := Nat.div_add_mod (10 + s.w) s.w
  have h2 := Nat.mod_lt (10 + s.w) hw
  unfold g
  rw [Nat.mul_comm]
  omega

theorem entry_lt (hw : 0 < s.w) {i : ℕ} (hi : i < 11) : i / s.g < s.w :=
  (Nat.div_lt_iff_lt_mul (g_pos hw)).2 (by rw [Nat.mul_comm]; exact hi.trans_le (cover hw))

theorem row_lt (hw : 0 < s.w) {ρ : ℕ} (hρ : ρ < s.E) : s.row ρ < s.k + s.w := by
  unfold row
  split_ifs with h
  · have hk : 0 < s.k := Nat.pos_of_ne_zero fun e => by simp [e] at h
    have := Nat.mod_lt ρ hk
    omega
  · have := entry_lt hw (i := ρ - s.g * s.k) (by unfold E at hρ; omega)
    omega

end Shape

end Aggregate.Iop.Mod
