import MoulinTracked.Proof.Lines35.SignData

namespace MoulinTracked.Proof.Lines35.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z250_ok : chkZ 1235 121 250 muT muF z0T r250 = true := by decide +kernel

end MoulinTracked.Proof.Lines35.Sign
