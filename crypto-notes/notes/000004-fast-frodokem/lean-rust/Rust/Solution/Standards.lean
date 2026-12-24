import Rust.Challenge.Standards
import Rust.Proof.Standards

namespace FrodoRust.Solution

open FrodoAsm.Verus

theorem AES_128 : Challenge.AES_128 := fun _ _ => Kem.aes_eq
theorem SHAKE128 : Challenge.SHAKE128 := shake128_eq
theorem SHAKE256 : Challenge.SHAKE256 := Kem.shake256_eq

end FrodoRust.Solution
