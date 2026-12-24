import MoulinTracked.Proof.Lines18.SignData

namespace MoulinTracked.Proof.Lines18.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z180_ok : chkZ 510 144 180 muT muF z0T r180 = true := by decide +kernel

end MoulinTracked.Proof.Lines18.Sign
