import Refine.RangeKeys.Proof.Drawn.Sampler
/-! # One draw, run in the kernel -/
namespace Refine.RangeKeys.Drawn
open Spec
set_option maxRecDepth 100000

def key3State1 : ℕ := 0xfdd7b8ded039959aac18a47c1c6544392f78313c6fbe5dc3bc98ebdcdc175a78638380d1f565e1b4f522a7dd67e180002973262bb17abec4773f70ad3c79b327cf1c78547acc322497fa185c93fbaf5221d0a98fecb21a3976e4a591d05d83f795e9f87f2d8a3d6325043f9e7c3b352483ba7f9a466e0960f9375d3a3a263fb0f8d4ccd95ab9e76fbcdb43eb65a966e930ce2c033e813ba1022e08dbe084135a32301402566ce02bd674e1ff50126d8c6fce31584b013653003a9a0d95fc8ef4c5e97a988e02e421
def key3State2 : ℕ := 0xf9ce5b618ffcf9003874abb7372506c9c889678aa6ca4d5d183f2b603751fc25e0785801a16c7a3a479695e24c10ab7b3dc5d57eac3467317f978f462890b9e0f93becbb31d82018693b80a4509dbbbe2f4f69c4583e2a7240587cc30a01c00fbf825d92f871cf6d7d332e2d930d6ab0283006fe04276c7a64f6654e04fd532864681f567ab1bec5adc0d9975e07519b29cf6f4370c35145b681d92ab85bcaf039978b7915c3c40965c13234729266d1c932e32deae99b81b1c7f1ea6532e721451f7c26dca3eea4
theorem key3_run1 : chunk (opening (input (stem sid 3 0 (seedOf 3 0)))) 301 0 [1, 7] 5 512 10 key3 0 key3State1 = true := by
  rewrite [input, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
theorem key3_run2 : chunk key3State1 361 24 [1, 5] 6 512 10 key3 5 key3State2 = true := by
  decide +kernel

end Refine.RangeKeys.Drawn
