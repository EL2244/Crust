import Proof.Standards.Keccak

/-!
# Known answers of Keccak-f[1600] on lanes

They test how `keccak_f` reads and writes lanes: the permutation of the state of zeros, and the first
output lanes of SHAKE256 of the 135 bytes `00` to `86`, from the `hashlib` of Python.
-/

namespace FrodoAsm.KeccakTests

open Keccak

/-- The permutation of the state of zeros. -/
theorem KECCAK_F_ZERO_KAT :
    keccak_f (List.replicate 25 0) =
      [
        0xf1258f7940e1dde7, 0x84d5ccf933c0478a, 0xd598261ea65aa9ee, 0xbd1547306f80494d,
        0x8b284e056253d057, 0xff97a42d7f8e6fd4, 0x90fee5a0a44647c4, 0x8c5bda0cd6192e76,
        0xad30a6f71b19059c, 0x30935ab7d08ffc64, 0xeb5aa93f2317d635, 0xa9a6e6260d712103,
        0x81a57c16dbcf555f, 0x43b831cd0347c826, 0x01f22f1a11a5569f, 0x05e5635a21d9ae61,
        0x64befef28cc970f2, 0x613670957bc46611, 0xb87c5a554fd00ecb, 0x8c3ee88a1ccf32c8,
        0x940c7922ae3a2614, 0x1841f924a2c509e4, 0x16f53526e70465c2, 0x75f644e97f30a13b,
        0xeaf1ff7b5ceca249] := by
  rw [keccak_f_eq]
  decide +kernel

/-- The first 136 bytes of SHAKE256 of the bytes `00` to `86`. The padding bytes `1f` and `80`
fall in the same byte, `9f`. -/
theorem SHAKE256_BLOCK_KAT :
    (keccak_f
        [
          0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x1716151413121110, 0x1f1e1d1c1b1a1918,
          0x2726252423222120, 0x2f2e2d2c2b2a2928, 0x3736353433323130, 0x3f3e3d3c3b3a3938,
          0x4746454443424140, 0x4f4e4d4c4b4a4948, 0x5756555453525150, 0x5f5e5d5c5b5a5958,
          0x6766656463626160, 0x6f6e6d6c6b6a6968, 0x7776757473727170, 0x7f7e7d7c7b7a7978,
          0x9f86858483828180, 0, 0, 0,
          0, 0, 0, 0,
          0]).take 17 =
      [
        0xf5a2d84a62ae5dc4, 0x7f7357759dac7baa, 0xbea670dbee961cd9, 0xe0ad4e847ad57455,
        0x98101a08bf56407f, 0x428c183281ea1c10, 0x221e7d68b4fe3621, 0xf4b8dfbe28fdf309,
        0x1135760185ba8c46, 0x3b403745c1c907f5, 0x3f4c7b60894a80f7, 0xc611c4c04e48fd5a,
        0xb20c2a4b78d8611e, 0x3227e3a4449fef81, 0x340e5b8731a1abad, 0xb183ea3fe6d187d5,
        0xf9b841d03042a077] := by
  rw [keccak_f_eq]
  decide +kernel

end FrodoAsm.KeccakTests
