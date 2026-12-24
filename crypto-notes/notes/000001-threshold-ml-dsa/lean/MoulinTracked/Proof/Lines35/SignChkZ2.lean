import MoulinTracked.Proof.Lines35.SignData

namespace MoulinTracked.Proof.Lines35.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z40_ok : chkZ 1232 121 40 muT muF z0T r40 = true := by decide +kernel
theorem z46_ok : chkZ 395 121 46 muT muF z0T r46 = true := by decide +kernel

end MoulinTracked.Proof.Lines35.Sign
