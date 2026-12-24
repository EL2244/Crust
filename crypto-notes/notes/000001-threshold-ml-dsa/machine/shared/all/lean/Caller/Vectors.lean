import Caller.Base
/-! The three hashes on the string abc, for HMAC under the key 0, 1, …, 63, as a stock library gives them. -/
namespace Threshold.Caller
#guard num (sha3 (str "abc")) = 0xf053ec4e27f89265a5d508f44c0b34574093e34776c57e1ac9f32a19e916e1102e71d240025d4f880df744748221f6086e096b4b92cd93568a16571a0b8551b7
#guard num (digest (str "abc")) = 0xe451e70188bd06eb4f2aa162e426879faa1f7e52c04457c786536a18ef5ba1d539578be737ea944feee1f1f83045b48d4d11c40c0863681c77a8601360663348
#guard num (hmac (List.range 64) (str "abc")) = 0x5f33c3e1302827a2de184117730dc89817eba404d7ab930940ac64114f2e4a4019a589d69306aaed59a136076f0f5b6982009af5215cedd39b0d450d4ec2111a
end Threshold.Caller
