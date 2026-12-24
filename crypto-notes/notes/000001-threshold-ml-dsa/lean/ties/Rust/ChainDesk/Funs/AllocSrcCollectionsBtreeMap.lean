-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainDesk.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : chain_prepared.Ext]

/-- Trait implementation: [alloc::collections::btree::map::{impl core::default::Default for alloc::collections::btree::map::BTreeMap<K, V, alloc::alloc::Global>}]
    Source: 'alloc/src/collections/btree/map.rs' -/
@[reducible]
def _root_.chain_prepared.alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault (K :
  Type) (V : Type) : core.default.Default (alloc.collections.btree.map.BTreeMap
  K V Global) := {
  default :=
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default
    K V
}

end chain_prepared
