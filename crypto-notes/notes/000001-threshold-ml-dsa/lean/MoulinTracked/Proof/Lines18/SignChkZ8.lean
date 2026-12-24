import MoulinTracked.Proof.Lines18.SignData

namespace MoulinTracked.Proof.Lines18.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z124_ok : chkZ 1212 144 124 muT muF z0T r124 = true := by decide +kernel
theorem z136_ok : chkZ 391 144 136 muT muF z0T r136 = true := by decide +kernel

end MoulinTracked.Proof.Lines18.Sign
