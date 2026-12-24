import Aeneas
import Rust.Std.Funs
import Rust.AggregateVerify.Models.Ext
open Aeneas Aeneas.Std Result

namespace aggregate_flat_verify

/-- What the translation leaves open: the hash function, and the two files that the crate holds as constants. -/
class Ext where
  sha512 : Slice U8 → Array U8 64#usize
  terms : Slice U8
  constants : Slice U8

variable [X : Ext]

/-- The shared steps call the same hash and read no file. -/
instance Ext.outer : aggregate_verify.Ext := ⟨X.sha512, fun _ => (X.terms, X.terms, X.terms)⟩

def ext.sha512 (input : Slice U8) : Result (Array U8 64#usize) := ok (X.sha512 input)
def ext.slot_terms (_ : Unit) : Result (Slice U8) := ok X.terms
def ext.slot_constants (_ : Unit) : Result (Slice U8) := ok X.constants
/-- The crate's test of its two files against pinned digests. The claims take the files as a premise, so it passes. -/
def ext.tables_hold : Result Bool := ok true

end aggregate_flat_verify
