import Complete.Digits
/-! The largest number of lists of 12 digits below 5 with one value. -/
namespace MlDsa.Complete.Digits
theorem checked : check 8 8380417 5 root [5, 25, 1, 5, 25, 1, 5, 25, 3, 15, 19, 55] = true := by decide +kernel
theorem most {y : Nat} (hy : y < 8380417) : count 8380417 5 root 12 y ≤ 55 := count_le (by decide) (by decide) checked hy
end MlDsa.Complete.Digits
