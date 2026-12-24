import Aeneas
/-! # Bound and RangeBounds: the two ends of a range -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
/-- core::ops::Bound. -/
inductive core.ops.range.Bound (T : Type) where
  | Included : T → core.ops.range.Bound T
  | Excluded : T → core.ops.range.Bound T
  | Unbounded : core.ops.range.Bound T
/-- core::ops::RangeBounds. -/
structure core.ops.range.RangeBounds (Self T : Type) where
  start_bound : Self → Result (core.ops.range.Bound T)
  end_bound : Self → Result (core.ops.range.Bound T)
/-- The range ..=end. -/
structure core.ops.range.RangeToInclusive (Idx : Type) where
  «end» : Idx
namespace core.ops.range
variable {T : Type}
def RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound (T : Type) (_ : Std.core.ops.range.RangeFull) : Result (Bound T) :=
  ok .Unbounded
def RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound (T : Type) (_ : Std.core.ops.range.RangeFull) : Result (Bound T) :=
  ok .Unbounded
def RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound (r : Std.core.ops.range.RangeFrom T) : Result (Bound T) :=
  ok (.Included r.start)
def RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound (_ : Std.core.ops.range.RangeFrom T) : Result (Bound T) :=
  ok .Unbounded
def RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound (_ : Std.core.ops.range.RangeTo T) : Result (Bound T) :=
  ok .Unbounded
def RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound (r : Std.core.ops.range.RangeTo T) : Result (Bound T) :=
  ok (.Excluded r.«end»)
def Range.Insts.CoreOpsRangeRangeBounds.start_bound (r : Std.core.ops.range.Range T) : Result (Bound T) :=
  ok (.Included r.start)
def Range.Insts.CoreOpsRangeRangeBounds.end_bound (r : Std.core.ops.range.Range T) : Result (Bound T) :=
  ok (.Excluded r.«end»)
/-- Rust does not fix the ends once the range has been run through as an iterator, and the models fail there. -/
def RangeInclusive.unspent (r : Std.core.ops.range.RangeInclusive T) (x : T) : Result (Bound T) :=
  if r.exhausted then fail .panic else ok (.Included x)
def RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound (r : Std.core.ops.range.RangeInclusive T) :
    Result (Bound T) := RangeInclusive.unspent r r.start
def RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound (r : Std.core.ops.range.RangeInclusive T) :
    Result (Bound T) := RangeInclusive.unspent r r.«end»
def RangeToInclusive.Insts.CoreOpsRangeRangeBounds.start_bound (_ : RangeToInclusive T) : Result (Bound T) :=
  ok .Unbounded
def RangeToInclusive.Insts.CoreOpsRangeRangeBounds.end_bound (r : RangeToInclusive T) : Result (Bound T) :=
  ok (.Included r.«end»)
end core.ops.range
def PairBoundBound.Insts.CoreOpsRangeRangeBounds.start_bound {T : Type}
    (r : core.ops.range.Bound T × core.ops.range.Bound T) : Result (core.ops.range.Bound T) := ok r.1
def PairBoundBound.Insts.CoreOpsRangeRangeBounds.end_bound {T : Type}
    (r : core.ops.range.Bound T × core.ops.range.Bound T) : Result (core.ops.range.Bound T) := ok r.2
