import Proof.Frodo.Sample

/-!
# Known answers of the FrodoKEM sampler

The three tables are Table 5 of draft-longa-cfrg-frodokem-03 without the last entry of each column,
filled to twelve entries with 32767, which no value is above. The first three theorems are the
sample at both sides of each entry below 32767, with both signs, and at the first and the last
words. The answers are read from section 6.5: at `t = T i` the sample is `i`, and at
`t = T i + 1` it is `i + 1`. The kernel evaluates each check.
-/

namespace FrodoAsm.FrodoTests

open Frodo

/-- The bytes of a list of numbers of 16 bits. -/
def bytes_of (l : List Nat) : List (BitVec 8) :=
  l.flatMap fun v => [BitVec.ofNat 8 (v % 256), BitVec.ofNat 8 (v / 256)]

/-- The table of the sets with `n = 640`. -/
def table_640 : List (BitVec 8) :=
  bytes_of [4643, 13363, 20579, 25843, 29227, 31145, 32103, 32525, 32689, 32745, 32762, 32766]

/-- Samples under the table of the sets with `n = 640`. -/
theorem SAMPLE_640_KAT :
    List.map (sample_word table_640)
      [0, 1, 9286, 9287, 9288, 9289, 26726, 26727, 26728, 26729, 41158, 41159, 41160, 41161,
       51686, 51687, 51688, 51689, 58454, 58455, 58456, 58457, 62290, 62291, 62292, 62293,
       64206, 64207, 64208, 64209, 65050, 65051, 65052, 65053, 65378, 65379, 65380, 65381,
       65490, 65491, 65492, 65493, 65524, 65525, 65526, 65527, 65532, 65533, 65534, 65535,
       65534, 65535] =
      [0, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 3, -3, 3, -3, 4, -4, 4, -4, 5, -5, 5, -5, 6,
       -6, 6, -6, 7, -7, 7, -7, 8, -8, 8, -8, 9, -9, 9, -9, 10, -10, 10, -10, 11, -11, 11,
       -11, 12, -12, 12, -12] := by
  decide +kernel

/-- The table of the sets with `n = 976`. -/
def table_976 : List (BitVec 8) :=
  bytes_of [5638, 15915, 23689, 28571, 31116, 32217, 32613, 32731, 32760, 32766, 32767, 32767]

/-- Samples under the table of the sets with `n = 976`. -/
theorem SAMPLE_976_KAT :
    List.map (sample_word table_976)
      [0, 1, 11276, 11277, 11278, 11279, 31830, 31831, 31832, 31833, 47378, 47379, 47380,
       47381, 57142, 57143, 57144, 57145, 62232, 62233, 62234, 62235, 64434, 64435, 64436,
       64437, 65226, 65227, 65228, 65229, 65462, 65463, 65464, 65465, 65520, 65521, 65522,
       65523, 65532, 65533, 65534, 65535, 65534, 65535] =
      [0, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 3, -3, 3, -3, 4, -4, 4, -4, 5, -5, 5, -5, 6,
       -6, 6, -6, 7, -7, 7, -7, 8, -8, 8, -8, 9, -9, 9, -9, 10, -10, 10, -10] := by
  decide +kernel

/-- The table of the sets with `n = 1344`. -/
def table_1344 : List (BitVec 8) :=
  bytes_of [9142, 23462, 30338, 32361, 32725, 32765, 32767, 32767, 32767, 32767, 32767, 32767]

/-- Samples under the table of the sets with `n = 1344`. -/
theorem SAMPLE_1344_KAT :
    List.map (sample_word table_1344)
      [0, 1, 18284, 18285, 18286, 18287, 46924, 46925, 46926, 46927, 60676, 60677, 60678,
       60679, 64722, 64723, 64724, 64725, 65450, 65451, 65452, 65453, 65530, 65531, 65532,
       65533, 65534, 65535] =
      [0, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 3, -3, 3, -3, 4, -4, 4, -4, 5, -5, 5, -5, 6,
       -6, 6, -6] := by
  decide +kernel

/-- The contract holds of four words and their samples, a negative one modulo `2 ^ 16`. -/
theorem SAMPLES_KAT :
    samples table_976 (bytes_of [0, 11279, 65534, 65535]) (bytes_of [0, 65535, 10, 65526]) :=
  samples_of rfl (by decide +kernel)

end FrodoAsm.FrodoTests
