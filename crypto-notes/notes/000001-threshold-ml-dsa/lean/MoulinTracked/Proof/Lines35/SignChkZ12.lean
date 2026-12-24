import MoulinTracked.Proof.Lines35.SignData

namespace MoulinTracked.Proof.Lines35.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z200_ok : chkZ 1234 121 200 muT muF z0T r200 = true := by decide +kernel
theorem z224_ok : chkZ 181 121 224 muT muF z0T r224 = true := by decide +kernel

end MoulinTracked.Proof.Lines35.Sign
