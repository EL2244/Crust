-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GlazeLasting.Funs
import Rust.GlazeDealer.Funs
import Rust.GlazeJoinedKeys.Funs
import Rust.GlazeJoinedSign.Funs
import Rust.GlazeJoinedPool.Funs
import Rust.GlazeLastingStreams.Funs
import Rust.GlazeLastingRing.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::trees::Names]
    Source: 'glaze/lasting/src/trees.rs' -/
structure trees.Names where
  node : lanes.Prefix
  mark : lanes.Prefix
  pad : lanes.Prefix
  check : alloc.vec.Vec Std.U8

/-- [glaze_lasting::columns::Prover]
    Source: 'glaze/lasting/src/columns.rs' -/
structure columns.Prover where
  names : trees.Names
  depth : Std.Usize
  roots : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  tags : code.Table

/-- [glaze_lasting::trees::Punctured]
    Source: 'glaze/lasting/src/trees.rs' -/
structure trees.Punctured where
  digits : moulin_core.secret.Secret (alloc.vec.Vec Std.U16)
  paths : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)

/-- [glaze_lasting::columns::Verifier]
    Source: 'glaze/lasting/src/columns.rs' -/
structure columns.Verifier where
  names : trees.Names
  depth : Std.Usize
  held : trees.Punctured
  keys : code.Table

/-- [glaze_lasting::columns::Fresh]
    Source: 'glaze/lasting/src/columns.rs' -/
structure columns.Fresh where
  values : code.Table
  tags : code.Table

/-- [glaze_lasting::columns::Keys]
    Source: 'glaze/lasting/src/columns.rs' -/
structure columns.Keys where
  keys : code.Table

/-- [glaze_lasting::trees::Level]
    Source: 'glaze/lasting/src/trees.rs' -/
structure trees.Level where
  tree : Std.Usize
  level : Std.Usize
  size : Std.Usize
  words : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)

end glaze_lasting
