-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Layout
import Rust.AggregateVerify.Types.Lib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::layout::sum_within]:
    Source: 'aggregate/verify/src/layout.rs' -/
def _root_.aggregate_verify.layout.sum_within
  (a : Std.Usize) (b : Std.Usize) (most : Std.Usize) : Result Bool := do
  if a <= most
  then let i ← most - a
       ok (b <= i)
  else ok false

/-- [aggregate_verify::layout::check_layout]:
    Source: 'aggregate/verify/src/layout.rs' -/
def _root_.aggregate_verify.layout.check_layout
  (l : base.Layout) (stack : layout.Stack) :
  Result (core.result.Result Unit base.Error)
  := do
  let ok1 : Bool ←
    if l.mu <= stack.mu_max
    then
      do
      let i ← lift (UScalar.cast .U64 l.mu)
      if i <= base.Layout.MAX_MU
      then
        let b ← layout.sum_within l.mi 5#usize stack.m_max
        if b
        then
          if l.sl >= 6#usize
          then
            if l.sl <= l.mu
            then
              let b1 ← layout.sum_within l.lu 6#usize l.mu
              if b1
              then
                if l.nn <= l.nb
                then
                  let i1 ← l.mu - 6#usize
                  let i2 ← i1 - l.lu
                  let i3 ← 1#usize <<< i2
                  layout.sum_within l.nb l.na i3
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  base.check ok1 base.Check.Layout

/-- [aggregate_verify::layout::MAX_KINDS]
    Source: 'aggregate/verify/src/layout.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.layout.MAX_KINDS : Std.U64 := 256#u64

end aggregate_verify
