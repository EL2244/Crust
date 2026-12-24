import MoulinTracked.Proof.Lines35.SignData

namespace MoulinTracked.Proof.Lines35.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z52_ok : chkZ 659 121 52 muT muF z0T r52 = true := by decide +kernel
theorem z58_ok : chkZ 395 121 58 muT muF z0T r58 = true := by decide +kernel

end MoulinTracked.Proof.Lines35.Sign
