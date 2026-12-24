import Rust.Std.Models
/-! # More of Duration -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
namespace core.time.Duration
/-- The greatest count of nanoseconds. -/
def most : Nat := 2 ^ 64 * 10 ^ 9 - 1
/-- The span of n nanoseconds, or the greatest span. -/
def capped (n : Nat) : core.time.Duration := ⟨min n most, by unfold most; omega⟩
/-- The span of n nanoseconds, if it fits. -/
def fitted (n : Nat) : Option core.time.Duration := if h : n < 2 ^ 64 * 10 ^ 9 then some ⟨n, h⟩ else none
def ZERO : Result core.time.Duration := ok (capped 0)
def MAX : Result core.time.Duration := ok (capped most)
def Insts.CoreDefaultDefault.default : Result core.time.Duration := ok (capped 0)
def Insts.CoreCloneClone.clone (a : core.time.Duration) : Result core.time.Duration := ok a
/-- new carries whole seconds out of the nanoseconds, and panics if they do not fit. -/
def new (s : U64) (n : U32) : Result core.time.Duration := ofNanos (s.val * 10 ^ 9 + n.val)
def from_secs (s : U64) : Result core.time.Duration := ok (capped (s.val * 10 ^ 9))
def from_millis (s : U64) : Result core.time.Duration := ok (capped (s.val * 10 ^ 6))
def from_micros (s : U64) : Result core.time.Duration := ok (capped (s.val * 10 ^ 3))
def from_nanos (s : U64) : Result core.time.Duration := ok (capped s.val)
def as_secs (a : core.time.Duration) : Result U64 := ok ⟨BitVec.ofNat 64 (a.nanos / 10 ^ 9)⟩
def subsec_nanos (a : core.time.Duration) : Result U32 := ok ⟨BitVec.ofNat 32 (a.nanos % 10 ^ 9)⟩
def as_millis (a : core.time.Duration) : Result U128 := ok ⟨BitVec.ofNat 128 (a.nanos / 10 ^ 6)⟩
def as_micros (a : core.time.Duration) : Result U128 := ok ⟨BitVec.ofNat 128 (a.nanos / 10 ^ 3)⟩
def checked_add (a b : core.time.Duration) : Result (Option core.time.Duration) := ok (fitted (a.nanos + b.nanos))
def checked_mul (a : core.time.Duration) (n : U32) : Result (Option core.time.Duration) := ok (fitted (a.nanos * n.val))
def saturating_add (a b : core.time.Duration) : Result core.time.Duration := ok (capped (a.nanos + b.nanos))
def saturating_sub (a b : core.time.Duration) : Result core.time.Duration := ok (capped (a.nanos - b.nanos))
def saturating_mul (a : core.time.Duration) (n : U32) : Result core.time.Duration := ok (capped (a.nanos * n.val))
def Insts.CoreOpsArithAddDurationDuration.add (a b : core.time.Duration) : Result core.time.Duration :=
  ofNanos (a.nanos + b.nanos)
/-- a - b panics if b is longer. -/
def Insts.CoreOpsArithSubDurationDuration.sub (a b : core.time.Duration) : Result core.time.Duration :=
  if a.nanos < b.nanos then fail .panic else ok (capped (a.nanos - b.nanos))
/-- a / n panics at zero. -/
def Insts.CoreOpsArithDivU32Duration.div (a : core.time.Duration) (n : U32) : Result core.time.Duration :=
  if n.val = 0 then fail .panic else ok (capped (a.nanos / n.val))
def Insts.CoreFmtDebug.fmt (_ : core.time.Duration) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
end core.time.Duration
