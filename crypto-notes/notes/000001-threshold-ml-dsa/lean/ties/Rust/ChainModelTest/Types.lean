-- Written by code/translate.sh from the crate chain-model-test. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Std.Extra.BTreeSet
import Rust.Std.Extra.Bytes
import Rust.Std.Extra.NonZero
import Rust.Std.Extra.NonZeroMore
import Rust.Std.Extra.Ordered
import Rust.Std.Extra.VecDeque
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_model_test

/-- [chain_model_test::map_ends_step::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.map_ends_step.closure := Std.U64

/-- [chain_model_test::set_step::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.set_step.closure := Std.U64

/-- [chain_model_test::deque_step::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.deque_step.closure := Std.U64

/-- [chain_model_test::c_option_more::{closure#2}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_option_more.closure_2 := Unit

/-- [chain_model_test::c_option_more::{closure#1}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_option_more.closure_1 := Unit

/-- [chain_model_test::c_option_more::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_option_more.closure := Unit

/-- [chain_model_test::c_option_more::{closure#4}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_option_more.closure_4 := Option Std.U64

/-- [chain_model_test::c_option_more::{closure#3}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_option_more.closure_3 := Unit

/-- [chain_model_test::c_option_mut::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_option_mut.closure := Unit

/-- [chain_model_test::c_result_more::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_result_more.closure := Unit

/-- [chain_model_test::c_result_more::{closure#2}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_result_more.closure_2 := Unit

/-- [chain_model_test::c_result_more::{closure#1}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_result_more.closure_1 := Unit

/-- [chain_model_test::c_narrowing::{closure#8}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_8 := Unit

/-- [chain_model_test::c_narrowing::{closure#7}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_7 := Unit

/-- [chain_model_test::c_narrowing::{closure#6}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_6 := Unit

/-- [chain_model_test::c_narrowing::{closure#5}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_5 := Unit

/-- [chain_model_test::c_narrowing::{closure#4}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_4 := Unit

/-- [chain_model_test::c_narrowing::{closure#3}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_3 := Unit

/-- [chain_model_test::c_narrowing::{closure#2}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_2 := Unit

/-- [chain_model_test::c_narrowing::{closure#1}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_1 := Unit

/-- [chain_model_test::c_narrowing::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure := Unit

/-- [chain_model_test::c_vec_more::{closure#1}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_vec_more.closure_1 := Unit

/-- [chain_model_test::c_vec_more::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_vec_more.closure := Std.U64

/-- [chain_model_test::c_sort::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_sort.closure := Unit

/-- [chain_model_test::c_iter_more::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_iter_more.closure := Unit

/-- [chain_model_test::c_iter_more::{closure#1}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_iter_more.closure_1 := Std.U64

/-- [chain_model_test::c_ordered_map::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_ordered_map.closure := Unit

/-- [chain_model_test::Holder]
    Source: 'model-test/src/lib.rs' -/
structure Holder where
  data : bytes.bytes.Bytes
  set : alloc.collections.btree.set.BTreeSet Std.U64 Global
  queue : alloc.collections.vec_deque.VecDeque Std.U64 Global
  map : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global
  time : core.time.Duration
  names : commonware_utils.ordered.Set Std.U64
  pairs : commonware_utils.ordered.Map Std.U64 Std.U64
  limit : Option (core.num.nonzero.NonZero Std.U32
    core.num.niche_types.NonZeroU32Inner)

/-- [chain_model_test::c_chains::{closure#7}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_7 := Std.U64

/-- [chain_model_test::c_chains::{closure#6}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_6 := Std.U64

/-- [chain_model_test::c_chains::{closure#5}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_5 := Std.U64

/-- [chain_model_test::c_chains::{closure#4}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_4 := Std.U64

/-- [chain_model_test::c_chains::{closure#3}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_3 := Std.U64

/-- [chain_model_test::c_chains::{closure#2}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_2 := Std.U64

/-- [chain_model_test::c_chains::{closure#1}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_1 := Std.U64

/-- [chain_model_test::c_chains::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure := Std.U64

/-- [chain_model_test::c_chains::{closure#9}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_9 := Std.U64

/-- [chain_model_test::c_chains::{closure#8}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_8 := Std.U64

/-- [chain_model_test::c_overrides::{closure#1}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_overrides.closure_1 := Unit

/-- [chain_model_test::c_overrides::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_overrides.closure := Unit

/-- [chain_model_test::Tag]
    Source: 'model-test/src/lib.rs' -/
def Tag := Std.U64 × Std.U64

/-- [chain_model_test::c_ties::{closure#1}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_ties.closure_1 := Unit

/-- [chain_model_test::c_ties::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_ties.closure := Unit

/-- [chain_model_test::Next]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def Next := Std.U64

/-- [chain_model_test::c_state::{closure#3}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_state.closure_3 := Std.U64

/-- [chain_model_test::c_state::{closure#2}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_state.closure_2 := Std.U64

/-- [chain_model_test::c_state::{closure#1}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_state.closure_1 := Std.U64

/-- [chain_model_test::c_state::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_state.closure := Std.U64

/-- [chain_model_test::c_lazy::{closure#8}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_8 := Std.U64

/-- [chain_model_test::c_lazy::{closure#7}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_7 := Std.U64

/-- [chain_model_test::c_lazy::{closure#6}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_6 := Std.U64

/-- [chain_model_test::c_lazy::{closure#5}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_5 := Unit

/-- [chain_model_test::c_lazy::{closure#4}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_4 := Std.U64

/-- [chain_model_test::c_lazy::{closure#3}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_3 := Std.U64

/-- [chain_model_test::c_lazy::{closure#2}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_2 := Std.U64

/-- [chain_model_test::c_lazy::{closure#1}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_1 := Std.U64

/-- [chain_model_test::c_lazy::{closure}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure := Std.U64

end chain_model_test
