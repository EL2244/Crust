import Pingo.Squares.Proof.Table

/-! # The short ranges, and the pairs of shell and radius -/
namespace Pingo.Squares.Bits
set_option Elab.async false

theorem range20 : Range 32 0 1024 :=
  range_of (J := 32) (g := 0) (k := 1024) odds_sound evens_sound (by decide +kernel)
theorem range24 : Range 43 0 4096 :=
  range_of (J := 43) (g := 0) (k := 4096) odds_sound evens_sound (by decide +kernel)

/-- The part of the first table that 34 tries can read. -/
noncomputable def odds' : Nat := low odds 1200000
/-- The same part of the second table. -/
noncomputable def evens' : Nat := low evens 1200000

theorem shell_of {H a b k : Nat} (h : (Nat.beq b (a + k) && radii odds' evens' 34 H a k) = true) : Shell 34 H a b := by
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  exact h.1 ▸ radii_sound (odds_sound.low _) (evens_sound.low _) k h.2

theorem shell0_0 : Shell 34 63636 32768 40768 := shell_of (k := 8000) (by decide +kernel)
theorem shell0_1 : Shell 34 63636 40768 48768 := shell_of (k := 8000) (by decide +kernel)
theorem shell0_2 : Shell 34 63636 48768 56768 := shell_of (k := 8000) (by decide +kernel)
theorem shell0_3 : Shell 34 63636 56768 63637 := shell_of (k := 6869) (by decide +kernel)
theorem shell0 : Shell 34 63636 32768 63637 := shell0_0.trans <| shell0_1.trans <| shell0_2.trans <| shell0_3
theorem shell1 : Shell 34 65579 63635 65580 := shell_of (k := 1945) (by decide +kernel)
theorem shell2 : Shell 34 66504 65578 66505 := shell_of (k := 927) (by decide +kernel)
theorem shell3 : Shell 34 67542 66503 67543 := shell_of (k := 1040) (by decide +kernel)
theorem shell4 : Shell 34 68525 67541 68526 := shell_of (k := 985) (by decide +kernel)
theorem shell5 : Shell 34 69432 68524 69433 := shell_of (k := 909) (by decide +kernel)
theorem shell6 : Shell 34 70491 69431 70492 := shell_of (k := 1061) (by decide +kernel)
theorem shell7 : Shell 34 71416 70490 71417 := shell_of (k := 927) (by decide +kernel)
theorem shell8 : Shell 34 72454 71415 72455 := shell_of (k := 1040) (by decide +kernel)
theorem shell9 : Shell 34 73427 72453 73428 := shell_of (k := 975) (by decide +kernel)
theorem shell10 : Shell 34 74743 73426 74744 := shell_of (k := 1318) (by decide +kernel)
theorem shell11 : Shell 34 76474 74742 76475 := shell_of (k := 1733) (by decide +kernel)
theorem shell12 : Shell 34 78477 76473 78478 := shell_of (k := 2005) (by decide +kernel)
theorem shell13 : Shell 34 81068 78476 81069 := shell_of (k := 2593) (by decide +kernel)
theorem shell14 : Shell 34 84377 81067 84378 := shell_of (k := 3311) (by decide +kernel)
theorem shell15_0 : Shell 34 98377 84376 92376 := shell_of (k := 8000) (by decide +kernel)
theorem shell15_1 : Shell 34 98377 92376 98378 := shell_of (k := 6002) (by decide +kernel)
theorem shell15 : Shell 34 98377 84376 98378 := shell15_0.trans <| shell15_1

end Pingo.Squares.Bits
