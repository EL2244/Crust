import MoulinTracked.Proof.Lines35.SignData

namespace MoulinTracked.Proof.Lines35.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z90_ok : chkZ 1233 121 90 muT muF z0T r90 = true := by decide +kernel
theorem z100_ok : chkZ 396 121 100 muT muF z0T r100 = true := by decide +kernel

end MoulinTracked.Proof.Lines35.Sign
