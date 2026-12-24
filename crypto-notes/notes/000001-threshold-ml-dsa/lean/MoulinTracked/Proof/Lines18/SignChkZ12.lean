import MoulinTracked.Proof.Lines18.SignData

namespace MoulinTracked.Proof.Lines18.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z200_ok : chkZ 1213 144 200 muT muF z0T r200 = true := by decide +kernel
theorem z224_ok : chkZ 178 144 224 muT muF z0T r224 = true := by decide +kernel

end MoulinTracked.Proof.Lines18.Sign
