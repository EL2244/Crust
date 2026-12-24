import MoulinTracked.Proof.Lines18.SignData

namespace MoulinTracked.Proof.Lines18.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z64_ok : chkZ 1211 144 64 muT muF z0T r64 = true := by decide +kernel
theorem z72_ok : chkZ 390 144 72 muT muF z0T r72 = true := by decide +kernel

end MoulinTracked.Proof.Lines18.Sign
