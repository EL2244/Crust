import Rust.Std.Funs
import Rust.Std.Extra.Dedup
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.SaturatingPow
import Rust.Std.Extra.SliceDefault
import Rust.Std.Extra.SortUnstable
import Rust.Std.Extra.StrLen
import Rust.Std.Extra.TrailingZeros
import Rust.Std.Extra.VecClear
import Rust.Std.Extra.VecRemove
import Rust.Std.Extra.ZeroizingZeroize
/-! # The type of an AES key in the crate seed-engine -/
open Aeneas Aeneas.Std Result

namespace seed_engine
/-- AES-256 under one key: the bytes of the key. -/
structure ext.Cipher where
  key : List U8
end seed_engine
