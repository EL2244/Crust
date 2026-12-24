import NistP.Protocol.Shell
/-!
# Routines on lists of words as operations of the group
-/
namespace NistP.Shell

open Classical in
/-- What the method computes, in the group: the sum of opposite points is reported by a flag, and `2 P` is
returned in its place. -/
noncomputable def ideal (C : Curve) (s : C.S) (hs : s ≠ 0) : Shell C where
  standIn := s
  standIn_ne := hs
  base k := k • C.G
  base_eq _ _ := rfl
  mul k P := k • P
  mul_eq _ _ _ _ := rfl
  add P Q := if P + Q = 0 then (P + P, true) else (P + Q, false)
  add_flag P Q _ _ := by split <;> simp [*]
  add_eq P Q _ _ h := by simp [h]
  inv k := k⁻¹
  inv_eq _ _ := rfl

end NistP.Shell
