import Refine.Flat203.Statement.Registration

/-! # The suite of the registered form in this build

The 203 bits are the error of one round. The error of the classical bounds is under 2^-74 at 2^128 calls, and
it passes 1 at 2^186 calls where it is paid for each of 2^14 keys. -/

namespace Refine.Flat203.Listed

/-- The suite of the model, and the tag in the labels of the hash. -/
noncomputable abbrev suite := Aggregate.Registered.three
@[inherit_doc suite]
abbrev tag : String := "203"

end Refine.Flat203.Listed
