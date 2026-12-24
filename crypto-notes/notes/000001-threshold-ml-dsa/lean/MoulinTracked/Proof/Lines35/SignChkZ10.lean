import MoulinTracked.Proof.Lines35.SignData

namespace MoulinTracked.Proof.Lines35.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z160_ok : chkZ 1234 121 160 muT muF z0T r160 = true := by decide +kernel

end MoulinTracked.Proof.Lines35.Sign
