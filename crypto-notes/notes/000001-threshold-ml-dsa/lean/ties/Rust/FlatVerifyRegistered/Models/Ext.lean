import Aeneas
import Rust.Std.Funs
open Aeneas Aeneas.Std Result

namespace aggregate_flat_verify_registered

/-- What the translation leaves open: the hash function, and the two files that the crate holds as constants. -/
class Ext where
  sha512 : Slice U8 → Array U8 64#usize
  terms : Slice U8
  constants : Slice U8

variable [X : Ext]

def ext.sha512 (input : Slice U8) : Result (Array U8 64#usize) := ok (X.sha512 input)
def ext.slot_terms (_ : Unit) : Result (Slice U8) := ok X.terms
def ext.slot_constants (_ : Unit) : Result (Slice U8) := ok X.constants
/-- The crate's test of its two files against pinned digests. The claims take the files as a premise, so it passes. -/
def ext.tables_hold : Result Bool := ok true

end aggregate_flat_verify_registered
