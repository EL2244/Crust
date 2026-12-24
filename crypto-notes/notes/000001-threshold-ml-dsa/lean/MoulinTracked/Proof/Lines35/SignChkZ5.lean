import MoulinTracked.Proof.Lines35.SignData

namespace MoulinTracked.Proof.Lines35.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z80_ok : chkZ 659 121 80 muT muF z0T r80 = true := by decide +kernel

end MoulinTracked.Proof.Lines35.Sign
