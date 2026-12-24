import MoulinTracked.Proof.Lines18.SignData

namespace MoulinTracked.Proof.Lines18.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem u9_ok : chkU 9 10 tabZ o9 = true := by decide +kernel
theorem u10_ok : chkU 10 8 tabZ o10 = true := by decide +kernel
theorem u11_ok : chkU 11 6 tabZ o11 = true := by decide +kernel
theorem u12_ok : chkU 12 6 tabZ o12 = true := by decide +kernel
theorem u13_ok : chkU 13 6 tabZ o13 = true := by decide +kernel
theorem u14_ok : chkU 14 6 tabZ o14 = true := by decide +kernel
theorem u15_ok : chkU 15 5 tabZ o15 = true := by decide +kernel
theorem u16_ok : chkU 16 5 tabZ o16 = true := by decide +kernel
theorem u17_ok : chkU 17 5 tabZ o17 = true := by decide +kernel

end MoulinTracked.Proof.Lines18.Sign
