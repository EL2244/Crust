import Refine.Flat203.Statement.Registration

/-! # The suite of the registered form in this build

The 142 bits are the error of one round. The error of the classical bounds is 2^-78 at 2^64 calls and over 1/2 at 2^128,
and it passes 1 at 2^122 calls where it is paid for each of 2^14 keys. So the level is category 1 at best, below ML-DSA-65's. -/

namespace Refine.FlatRegistered.Listed

/-- The suite of the model, and the tag in the labels of the hash. -/
noncomputable abbrev suite := Aggregate.Registered.one
@[inherit_doc suite]
abbrev tag : String := "142"

end Refine.FlatRegistered.Listed
