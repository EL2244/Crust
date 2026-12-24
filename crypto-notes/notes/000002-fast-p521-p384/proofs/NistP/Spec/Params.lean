/-!
# Domain parameters of P-521 and P-384

From NIST SP 800-186 (2023), sections 3.2.1.4 and 3.2.1.5. Plain numbers only; this file imports nothing, so that executable code can use it.
-/
namespace NistP

/-- The curve `y^2 = x^3 - 3x + b` over `F_p`, its base point `(gx, gy)` and its order `n`;
`bits` is the bit length of `p` and of `n`, `bytes` the length of an encoded number. -/
structure Params where
  p : Nat
  n : Nat
  b : Nat
  gx : Nat
  gy : Nat
  bits : Nat
  bytes : Nat
  deriving Repr, DecidableEq

def params521 : Params where
  p := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  n := 0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409
  b := 0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00
  gx := 0x00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66
  gy := 0x011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650
  bits := 521
  bytes := 66

def params384 : Params where
  p := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff
  n := 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
  b := 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
  gx := 0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7
  gy := 0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f
  bits := 384
  bytes := 48

theorem params521_p : params521.p = 2 ^ 521 - 1 := by decide +kernel

theorem params384_p : params384.p = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 := by decide +kernel

end NistP
