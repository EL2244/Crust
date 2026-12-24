import MoulinTracked.Proof.Lines18.SignData

namespace MoulinTracked.Proof.Lines18.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z52_ok : chkZ 508 144 52 muT muF z0T r52 = true := by decide +kernel
theorem z58_ok : chkZ 390 144 58 muT muF z0T r58 = true := by decide +kernel

end MoulinTracked.Proof.Lines18.Sign
