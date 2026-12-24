import MoulinTracked.Proof.Lines35.SignData

namespace MoulinTracked.Proof.Lines35.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z64_ok : chkZ 1233 121 64 muT muF z0T r64 = true := by decide +kernel
theorem z72_ok : chkZ 396 121 72 muT muF z0T r72 = true := by decide +kernel

end MoulinTracked.Proof.Lines35.Sign
