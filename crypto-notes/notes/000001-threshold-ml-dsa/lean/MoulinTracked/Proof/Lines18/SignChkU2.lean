import MoulinTracked.Proof.Lines18.SignData

namespace MoulinTracked.Proof.Lines18.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem u6_ok : chkU 6 20 tabZ o6 = true := by decide +kernel
theorem u7_ok : chkU 7 16 tabZ o7 = true := by decide +kernel
theorem u8_ok : chkU 8 12 tabZ o8 = true := by decide +kernel

end MoulinTracked.Proof.Lines18.Sign
