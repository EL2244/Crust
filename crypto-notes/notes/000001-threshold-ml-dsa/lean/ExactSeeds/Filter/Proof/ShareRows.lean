import ExactSeeds.Filter.Proof.Share
/-! # The counts of keys on the seven rows -/
namespace ExactSeeds.Filter.Proof
theorem share1 : ShareOk [44, 65, 143, 335, 739] 87492 99 true := by decide +kernel
theorem share2 : ShareOk [72, 95, 173, 343, 662] 85638 99 true := by decide +kernel
theorem share3 : ShareOk [80, 102, 177, 337, 631] 83632 99 true := by decide +kernel
theorem share4 : ShareOk [97, 119, 193, 345, 612] 84654 99 true := by decide +kernel
theorem share5 : ShareOk [97, 119, 193, 345, 612] 82209 90 true := by decide +kernel
theorem share6 : ShareOk [72, 95, 173, 343, 662] 84759 99 false := by decide +kernel
theorem share7 : ShareOk [80, 102, 177, 337, 631] 82813 99 false := by decide +kernel
end ExactSeeds.Filter.Proof
