import Refine.RangeKeys.Proof.Drawn.Sampler
/-! # One draw, run in the kernel -/
namespace Refine.RangeKeys.Drawn
open Spec
set_option maxRecDepth 100000

def key2State1 : ℕ := 0x449784ccf5e814b2a9176bda567c12d6d88716dbcdd9c5006f62892c4dcc1c68bfee56dfad90fcf383afaf06d6522fa69463e02a752a9fc353e96e8fd2f461cecbde7ffd89701e61298651991de6aafcec9096a3ffc066d33ee230b8d2bead7a42b41e3070f8215903e55aaa126017c394738d11cadda63e26b65af81580951a0bd7d0f5dd57054628692712e8aabbf261ec3e13b9acb0ad748f05b4847b2595d109f98771b7665b4c01cf62707deb0a1445abeb53e72d47a5cf2718372d335e6020cc77030f1da4
def key2State2 : ℕ := 0x48af4e0d4501db4468b8a7ff271fa4f158eeb3fa10a66343a295dd8d6d7b45839f0dad0e1278b92e8da2420f7f2424a00bda83a34fb3586dfc3704b0f4dcbfc23380302b9e9b428313bd6b3e1f0e791a0637d71bde0a677e2b1dca664dbef2c82e1a3f57f392ff3a81c4c429335e61adfe41b05bbe87183aae1b5bbf160594617a2ce6598b05df22785612c4f66f573cbbf3a2d1c206d303aaf7506f2db2e397c784bbd60b6d386d72d539253d69f55bebe51b06e6e0a9d4471383b2c094d9d207ae8c5fe742024f
theorem key2_run1 : chunk (opening (input (stem sid 2 0 (seedOf 2 0)))) 301 0 [1, 7] 5 512 10 key2 0 key2State1 = true := by
  rewrite [input, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
theorem key2_run2 : chunk key2State1 361 24 [1, 5] 6 512 10 key2 5 key2State2 = true := by
  decide +kernel

end Refine.RangeKeys.Drawn
