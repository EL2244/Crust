import Rust.MoulinMajorityFull.Types.Lib
import Rust.Std.SpecFuns
/-! # The models of guard.rs, and of the mark of a spent draw

hold is an assertion. In Rust a tripped guard sets a mark, and the step ends with Source. The model fails there, so a
proof that a call returns shows that no input trips a translated guard on its path. The macro twice! forms a value
twice in Rust and once in the translation. Its arguments make no call on the line and open each stream from the same
inputs, so the two values agree; this is argued by reading, and no proof shows it. anew! is read as its argument, so
the second forming and the test on it are translated. clearing! is read as its argument, table! forms its table at
each use, the marks for the test of constant time are erased, and alike! is read as ==.

clear and unspent, which read the marks of a tripped guard and of a spent draw, give Ok. Both presume that no mark
stands on the thread when a call starts. -/
open Aeneas Aeneas.Std Result

namespace moulin_majority_full.guard
/-- Fails unless the guard holds. -/
def hold (holds : Bool) : Result Unit := if holds then ok () else fail .panic
/-- Finds no mark of a tripped guard. -/
def clear : Result (core.result.Result Unit End) := ok (.Ok ())
end moulin_majority_full.guard

namespace moulin_majority_full.hash
/-- Finds no mark of a spent draw. -/
def unspent : Result (core.result.Result Unit End) := ok (.Ok ())
end moulin_majority_full.hash
