import MoulinTracked.Proof.Lines18.SignData

namespace MoulinTracked.Proof.Lines18.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem u4_ok : chkU 4 24 tabZ o4 = true := by decide +kernel
theorem u5_ok : chkU 5 20 tabZ o5 = true := by decide +kernel

end MoulinTracked.Proof.Lines18.Sign
