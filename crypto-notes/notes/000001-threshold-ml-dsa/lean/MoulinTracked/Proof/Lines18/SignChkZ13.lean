import MoulinTracked.Proof.Lines18.SignData

namespace MoulinTracked.Proof.Lines18.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z250_ok : chkZ 1214 144 250 muT muF z0T r250 = true := by decide +kernel

end MoulinTracked.Proof.Lines18.Sign
