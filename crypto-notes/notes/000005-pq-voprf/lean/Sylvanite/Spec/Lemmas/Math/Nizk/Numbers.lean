import Sylvanite.Spec.Math.Nizk.NumCheck
/-! The numbers of the four suites meet `NumA` and `NumB`. -/
namespace Sylvanite.Nizk

theorem numA_P192T : NumA 2146959361 31 14 923748721 34 97 22 25 15 56 202 7 7 211 := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem numB_P192T : NumB 2146959361 31 16 1137738560 64 216 22 31 22 235 202 6 1450775751 7 3 235 := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem numA_V192 : NumA 281255933378561 48 14 215451162547904 59 113 24 20 15 85 202 5 7 234 := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem numB_V192 : NumB 281255933378561 48 16 204658911238903 128 438 25 29 22 433 202 7 31031768164371 5 3 433 := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem numA_V192T : NumA 281255933378561 48 14 215451162547904 73 127 25 22 15 103 202 5 8 233 := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem numB_V192T : NumB 281255933378561 48 16 204658911238903 128 824 25 29 22 433 202 7 31031768164371 5 3 433 := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem numA_B192 : NumA 281255933378561 48 14 215451162547904 117 270 27 29 15 147 202 5 9 233 := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem numB_B192 : NumB 281255933378561 48 16 204658911238903 128 764 25 29 22 433 202 7 31031768164371 5 3 433 := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

end Sylvanite.Nizk
