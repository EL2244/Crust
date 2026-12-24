-- Written by code/translate.sh from the crate model-test. Do not edit.
import Aeneas
import Rust.Std.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace model_test

/-- [model_test::Both]
    Source: 'common/model-test/src/lib.rs' -/
structure Both where
  p : Std.U64
  q : Slice Std.U64
  r : Std.Usize

/-- [model_test::Own]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def Own := Std.U64

/-- [model_test::Id]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def Id := Std.U64

/-- [model_test::above::{closure#1}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.above.closure_1 := Unit

/-- [model_test::above::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.above.closure := Std.U64

/-- [model_test::number_step::{closure#2}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.number_step.closure_2 := Unit

/-- [model_test::number_step::{closure#1}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.number_step.closure_1 := Unit

/-- [model_test::number_step::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.number_step.closure := Unit

/-- [model_test::time::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.time.closure := Unit

/-- [model_test::c_then::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_then.closure := Slice Std.U64

/-- [model_test::c_is_ok_and::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_is_ok_and.closure := Std.U64

/-- [model_test::c_map_err::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_map_err.closure := Std.U64

/-- [model_test::c_contains_spent::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_contains_spent.closure := Unit

/-- [model_test::c_slice_all::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_slice_all.closure := Std.U64

/-- [model_test::c_slice_any::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_slice_any.closure := Std.U64

/-- [model_test::c_range_any::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_range_any.closure := Slice Std.U64

/-- [model_test::c_windows_all::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_windows_all.closure := Unit

/-- [model_test::c_chunks_map_collect::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_chunks_map_collect.closure := Unit

/-- [model_test::c_chunks_exact::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_chunks_exact.closure := Unit

/-- [model_test::c_position::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_position.closure := Std.U64

/-- [model_test::c_filter_map_collect::{closure#1}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_filter_map_collect.closure_1 := Unit

/-- [model_test::c_filter_map_collect::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_filter_map_collect.closure := Std.U64

/-- [model_test::c_first_last::{closure#2}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_first_last.closure_2 := Unit

/-- [model_test::c_first_last::{closure#1}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_first_last.closure_1 := Unit

/-- [model_test::c_first_last::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_first_last.closure := Unit

/-- [model_test::c_from_fn::{closure#1}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_from_fn.closure_1 := Slice Std.U64

/-- [model_test::c_from_fn::{closure#1}::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_from_fn.closure_1.closure := Slice Std.U64 × Std.Usize

/-- [model_test::c_from_fn::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_from_fn.closure := Slice Std.U64

/-- [model_test::c_from_fn_order::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_from_fn_order.closure := Std.U64

/-- [model_test::c_map_or::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_map_or.closure := Std.U64

/-- [model_test::c_option_calls::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_option_calls.closure := Std.U64

/-- [model_test::c_option_calls::{closure#1}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_option_calls.closure_1 := Std.U64

/-- [model_test::c_sum_i64::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_sum_i64.closure := Slice Std.U64

/-- [model_test::c_sum_u128::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_sum_u128.closure := Std.U64

/-- [model_test::c_saturating_checked::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_saturating_checked.closure := Unit

/-- [model_test::c_option_map::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_option_map.closure := Std.U64

/-- [model_test::c_sum_i32::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_sum_i32.closure := Unit

/-- [model_test::c_vec_order::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_vec_order.closure := Unit

/-- [model_test::c_pairs::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_pairs.closure := Unit

/-- [model_test::c_result_calls::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_result_calls.closure := Std.U64

/-- [model_test::c_and_then::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_and_then.closure := Std.U64

/-- [model_test::c_filter_map::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_filter_map.closure := Std.U64

/-- [model_test::c_mixed_eq::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_mixed_eq.closure := Unit

/-- [model_test::Odd]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def Odd := Std.U64

/-- [model_test::Bits]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def Bits := Std.U64

/-- [model_test::Next]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def Next := Std.U64

/-- [model_test::c_once_lock::{closure#2}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_once_lock.closure_2 := Slice Std.U64

/-- [model_test::c_once_lock::{closure#1}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_once_lock.closure_1 := Slice Std.U64

/-- [model_test::c_once_lock::{closure}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_once_lock.closure := Slice Std.U64

end model_test
