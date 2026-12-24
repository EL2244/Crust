import Mathlib
namespace Refine.MoulinMajorityFull

def wideOffset (M : ℕ) : ℕ := 2 ^ 62 / M * M

def wideSum (M : ℕ) (w : ℤ) : ℤ := ((wideOffset M : ℤ) + w % 2 ^ 64) % 2 ^ 64

theorem wideOffset_bounds (M : ℕ) (hM : 0 < M) : 2 ^ 62 < wideOffset M + M ∧ wideOffset M ≤ 2 ^ 62 := by
  unfold wideOffset
  exact ⟨Nat.lt_div_mul_add hM, Nat.div_mul_le_self _ _⟩

theorem wideSum_eq (M : ℕ) (w : ℤ) (lo : -(wideOffset M : ℤ) ≤ w) (hi : (wideOffset M : ℤ) + w < 2 ^ 64) :
    wideSum M w = wideOffset M + w := by
  unfold wideSum
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  exact Int.emod_eq_of_lt (by omega) hi

theorem wideSum_cast (M : ℕ) (w : ℤ) (lo : -(wideOffset M : ℤ) ≤ w) (hi : (wideOffset M : ℤ) + w < 2 ^ 64) :
    ((wideSum M w : ℤ) : ZMod M) = (w : ZMod M) := by
  have z : ((wideOffset M : ℤ) : ZMod M) = 0 := by
    unfold wideOffset
    push_cast
    rw [ZMod.natCast_self, mul_zero]
  rw [wideSum_eq M w lo hi, Int.cast_add, z, zero_add]

theorem wide_fits (M : ℕ) (w : ℤ) (hM : 0 < M) (hM' : M ≤ 2 ^ 62) (lo : -((2 ^ 62 - M : ℕ) : ℤ) ≤ w)
    (hi : w < 2 ^ 62) : -(wideOffset M : ℤ) ≤ w ∧ (wideOffset M : ℤ) + w < 2 ^ 64 := by
  obtain ⟨a, b⟩ := wideOffset_bounds M hM
  have a' : ((2 ^ 62 - M : ℕ) : ℤ) < wideOffset M := by omega
  have b' : (wideOffset M : ℤ) ≤ 2 ^ 62 := by exact_mod_cast b
  constructor <;> omega

end Refine.MoulinMajorityFull
