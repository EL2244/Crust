import Mathlib
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
namespace Cost
open Classical Finset

theorem sz'' : Nat.size 5 = 3 ∧ Nat.size 6 = 3 ∧ Nat.size 49 = 6 ∧ Nat.size 128 = 8 ∧ Nat.size 384 = 9 := by decide +kernel

end Cost
