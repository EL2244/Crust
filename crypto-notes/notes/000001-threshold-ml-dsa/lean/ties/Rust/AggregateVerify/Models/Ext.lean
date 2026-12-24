import Rust.AggregateVerify.Types
import Rust.Registry.Funs
open Aeneas Aeneas.Std Result

namespace aggregate_verify

/-- What the translation leaves open: the hash function, and what the accessors give for a row of the table of files. In
Rust the accessor of terms gives no byte if the file's digest is not the pinned one; files is free here, so it covers this test. -/
class Ext where
  sha512 : Slice U8 → Array U8 64#usize
  files : Usize → Slice U8 × Slice U8 × Slice U8

variable [X : Ext]

instance Ext.registry : aggregate_registry.Ext := { ext_sha512 := fun input => ok (X.sha512 input) }
def ext.sha512 (input : Slice U8) : Result (Array U8 64#usize) := ok (X.sha512 input)
def pins.fields.Pin.prefix (p : pins.pin.Pin) : Result (Slice U8) := ok (X.files p.files).1
def pins.fields.Pin.terms (p : pins.pin.Pin) : Result (Slice U8) := ok (X.files p.files).2.1
def pins.fields.Pin.pieces (p : pins.pin.Pin) : Result (Slice U8) := ok (X.files p.files).2.2

end aggregate_verify
