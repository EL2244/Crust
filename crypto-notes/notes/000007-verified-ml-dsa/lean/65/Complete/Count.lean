import Complete.Digits
/-! The largest number of lists of 10 digits below 9 with one value. -/
namespace MlDsa.Complete.Digits
theorem checked : check 10 8380417 9 root [9, 1, 9, 1, 9, 2, 18, 15, 71, 471] = true := by decide +kernel
theorem most {y : Nat} (hy : y < 8380417) : count 8380417 9 root 10 y ≤ 471 := count_le (by decide) (by decide) checked hy
end MlDsa.Complete.Digits
