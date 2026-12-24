import MoulinTracked.Proof.Lines18.SignData

namespace MoulinTracked.Proof.Lines18.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem z0_ok : chkZ 8 144 0 muT muF z0T r0 = true := by decide +kernel
theorem z8_ok : chkZ 387 144 8 muT muF z0T r8 = true := by decide +kernel
theorem z10_ok : chkZ 387 144 10 muT muF z0T r10 = true := by decide +kernel
theorem z12_ok : chkZ 387 144 12 muT muF z0T r12 = true := by decide +kernel
theorem z14_ok : chkZ 388 144 14 muT muF z0T r14 = true := by decide +kernel
theorem z16_ok : chkZ 388 144 16 muT muF z0T r16 = true := by decide +kernel
theorem z20_ok : chkZ 388 144 20 muT muF z0T r20 = true := by decide +kernel
theorem z24_ok : chkZ 506 144 24 muT muF z0T r24 = true := by decide +kernel
theorem z28_ok : chkZ 389 144 28 muT muF z0T r28 = true := by decide +kernel
theorem z32_ok : chkZ 507 144 32 muT muF z0T r32 = true := by decide +kernel
theorem z36_ok : chkZ 389 144 36 muT muF z0T r36 = true := by decide +kernel

end MoulinTracked.Proof.Lines18.Sign
