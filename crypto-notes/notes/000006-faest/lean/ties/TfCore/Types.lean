import Aeneas
import Faest.Spec.GF
import Faest.Spec.Prob
/-! # Models of the types of tf-core, whose code is not translated -/
open Aeneas Aeneas.Std Faest

namespace tf_core

abbrev gf128.Gf128 := GF 128

/-- An expanded key stands for the key. -/
structure aes.Aes128 where
  key : GF 128

/-- A sponge stands for its input so far. -/
structure shake.Shake (RATE : Usize) where
  input : Bits

/-- An output stream stands for the input and the number of bytes read so far. -/
structure shake.Xof (RATE : Usize) where
  input : Bits
  read : Nat

structure shake.ShakeTimes8 (RATE : Usize) where
  inputs : List Bits

end tf_core
