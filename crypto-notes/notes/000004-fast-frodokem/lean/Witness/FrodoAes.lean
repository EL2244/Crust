import Proof.Frodo.Aes
import Witness.AesFips197Vectors

/-!
# Known answers of the matrix from AES-128

Entries of the matrix of the seed that is the key of Appendix A.1 of FIPS 197. The values are from
the AES of the Python package `cryptography`. Each check of the specification rewrites the
transformations to the quick forms proved equal to them, and the kernel evaluates the result.
-/

namespace FrodoAsm.FrodoAesTests

open Frodo Fips197

/-- The 176 bytes of the key schedule of Appendix A.1 of FIPS 197. -/
def schedule : List (BitVec 8) :=
  (List.range 176).map fun i => byte (nth (i / 4) Examples.a1_words) (3 - i % 4)

/-- Eight entries of each of four rows: the first block, the last of `n = 976`, and two with
both bytes of both indices set. -/
theorem AES_ENTRY_KAT :
    ([(0, 0), (975, 968), (1343, 264), (258, 1336)].map fun p =>
        (List.range 8).map fun t => aes_entry schedule p.1 (p.2 + t)) =
      [[0xf77d, 0x0c6b, 0xb81a, 0xb399, 0x423e, 0x47f0, 0x1bb9, 0x6f54],
       [0xabd7, 0xf8a3, 0x349f, 0xac07, 0x13d5, 0xc819, 0x90ce, 0xd7a8],
       [0x2518, 0x793a, 0x6878, 0x9b56, 0xb497, 0x3193, 0x1c8d, 0xa072],
       [0x28e7, 0x5a19, 0x9be6, 0x0ce0, 0x341c, 0xe60c, 0xc8eb, 0x7b41]] := by
  simp only [aes_entry, cipher_eq, CIPHER, CIPHER_rounds,
    SUBBYTES_eq_table, MIXCOLUMNS_eq_xtimes]
  decide +kernel

/-- `AESE` and `AESMC` on the input and the key of FIPS 197, Appendix B, the first byte lowest. -/
theorem AESE_AESMC_KAT :
    aesmc (aese 0x340737e0a29831318d305a88a8f64332 0x3c4fcf098815f7aba6d2ae2816157e2b) =
      0x4c2606287ad3f8489a19cbe0e5816604 := by
  rw [aesmc_aese_eq, SUBBYTES_eq_table, MIXCOLUMNS_eq_xtimes]
  decide +kernel

end FrodoAsm.FrodoAesTests
